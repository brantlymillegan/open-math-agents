"""Compile the site-format proof files in distinct namespaces and apply their reductions."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("package", type=Path)
parser.add_argument("project", type=Path)
parser.add_argument("build", type=Path)
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--leaf", action="append", default=[], help="check only a particular problem ID")
parser.add_argument("--partial", action="store_true", help=argparse.SUPPRESS)
args = parser.parse_args()
package, project, build = [p.resolve() for p in (args.package, args.project, args.build)]
if args.jobs < 1:
    parser.error("--jobs must be positive")
pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
assert revision == pin, revision
toolchain = (project/"lean-toolchain").read_text().strip()
assert toolchain == "leanprover/lean4:v4.33.1", toolchain
env = dict(os.environ, ELAN_TOOLCHAIN=toolchain)
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                               cwd=project, env=env, text=True).strip().split(os.pathsep)
obj, src, logs = build/"obj", build/"src", build/"logs"
locks = build/"locks"
for folder in (obj, src, logs, locks):
    folder.mkdir(parents=True, exist_ok=True)
env["LEAN_PATH"] = os.pathsep.join([str(obj), *(str((project/p).resolve()) for p in paths if p)])

statement = "statements/oeis-a340230.lean"
def sha(data):
    return hashlib.sha256(data).hexdigest()

if args.partial:
    inputs = {k:Path(v) for k,v in json.loads((package/"selected.json").read_text()).items()}
    inputs[statement] = package/"site"/statement
else:
    manifest = json.loads((package/"manifest.json").read_text())
    inputs = {item["file"]:package/item["file"] for item in manifest["files"]}
    for item in manifest["files"]:
        assert sha(inputs[item["file"]].read_bytes()) == item["sha256"]
        assert sha((package/item["receipt"]).read_bytes()) == item["receipt_sha256"]
    inputs[statement] = package/statement
    assert sha(inputs[statement].read_bytes()) == manifest["statement_sha256"]

unknown = set(args.leaf) - {Path(rel).stem for rel in inputs if rel.startswith("proofs/")}
if unknown:
    parser.error("unknown leaf identifiers: " + ", ".join(sorted(unknown)))

def reduction_module(rid):
    return "OMAReductions.R_" + re.sub("[^a-zA-Z0-9]", "_", rid)

def statement_of(leaf):
    rid, h = leaf.rsplit(".",1)
    return reduction_module(rid).replace("OMAReductions.", "OMA.") + "." + h

modules, leaves = {}, []
def add(name, source, deps, audit=None):
    modules[name] = (source, deps, audit)

problem_module = "OMAStatements.S_oeis_a340230"
add(problem_module, inputs[statement].read_text(), [])
for rel, path in inputs.items():
    if rel == statement:
        continue
    name, source = path.stem, path.read_text()
    lines = source.splitlines(keepends=True)
    imports = [i for i, line in enumerate(lines) if line.startswith("import ")]
    deps = [dep for i in imports for dep in lines[i].split("--")[0].split()[1:]
            if not dep.startswith("Mathlib")]
    if rel.startswith("reductions/"):
        add(reduction_module(name), source, deps)
        continue
    if args.leaf and name not in args.leaf:
        continue
    label = "Leaf" + sha(rel.encode())[:16]
    mod = "A340230Checked." + label
    ns = "CheckedA340230" + label
    target = ns + ".OMA.solution"
    start = max(imports)+1
    isolated = ("".join(lines[:start]) + "\nnamespace " + ns + "\n" + "".join(lines[start:]) +
                "\nend " + ns + "\n\nexample : _root_." + statement_of(name) +
                " := _root_." + target + "\n#print axioms " + target + "\n")
    add(mod, isolated, deps, target)
    leaves.append((mod, target))

if not args.partial and not args.leaf:
    asm = (package/"Assembly.lean").read_text()
    add("Assembly", asm, [line.split()[1] for line in asm.splitlines() if line.startswith("import ")],
        "A340230.all_checked_leaves_imply_minimum")
    target = "A340230.packaged_minimum"
    body = ("import Assembly\n" + "".join("import "+mod+"\n" for mod,_ in leaves) +
            "\ntheorem " + target + " : type_of% @_root_.OMA.S_oeis_a340230.main :=\n" +
            "  A340230.all_checked_leaves_imply_minimum\n" +
            "".join("    _root_."+proof+"\n" for _,proof in leaves) + "\n#print axioms "+target+"\n")
    add("JoinedMinimum", body, ["Assembly", *(mod for mod,_ in leaves)], target)
    audit_name = "A340230.verified_minimum"
    audit_source = ("import JoinedMinimum\n\n"
                    "theorem " + audit_name + " : type_of% @_root_.OMA.S_oeis_a340230.main :=\n"
                    "  A340230.packaged_minimum\n\n"
                    "theorem OMA.solution : type_of% @_root_.OMA.S_oeis_a340230.main :=\n"
                    "  A340230.verified_minimum\n\n"
                    "example : IsLeast {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a340230.Good 7 m} 213536830501 :=\n"
                    "  OMA.solution\n\n#print axioms " + audit_name + "\n#print axioms OMA.solution\n")
    add("AuditJoinedMinimum", audit_source, ["JoinedMinimum"], audit_name)

def audit(log, name):
    if not name:
        return
    if f"'{name}' does not depend on any axioms" in log:
        return
    pattern = re.escape(f"'{name}' depends on axioms: ") + r"\[(.*?)\]"
    found = re.search(pattern, log, re.S)
    assert found and {x.strip() for x in found[1].split(",")} <= {
        "propext", "Classical.choice", "Quot.sound"}, (name, log[-700:])

signatures = {}
def compile_one(name):
    with (locks/(name+".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run(name)

def run(name):
    code, deps, axiom_target = modules[name]
    relative = Path(*name.split("."))
    source_file = (src/relative).with_suffix(".lean")
    object_file = (obj/relative).with_suffix(".olean")
    key_file = object_file.with_suffix(".sha256")
    log_file = logs/(name+".log")
    sig = sha((pin+"\n"+code+"\n"+"\n".join(signatures[d] for d in deps)).encode())
    if object_file.is_file() and key_file.is_file() and key_file.read_text() == sig:
        audit(log_file.read_text(), axiom_target)
        return sig, "cached"
    source_file.parent.mkdir(parents=True, exist_ok=True)
    object_file.parent.mkdir(parents=True, exist_ok=True)
    source_file.write_text(code)
    tmp = object_file.with_suffix(f".{os.getpid()}.pending")
    start = time.monotonic()
    with log_file.open("w") as log:
        res = subprocess.run(["lean", "-j1", "-DElab.async=false", "-o", tmp, source_file.relative_to(src)],
                             cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT)
    text = log_file.read_text()
    if res.returncode != 0:
        raise RuntimeError(name+" failed; see "+str(log_file)+"\n"+text[-900:])
    audit(text, axiom_target)
    tmp.replace(object_file)
    key_file.write_text(sig)
    return sig, f"{time.monotonic()-start:.1f}s"

order = TopologicalSorter({name: deps for name, (_, deps, _) in modules.items()})
order.prepare()
pending, ready = {}, []
with ThreadPoolExecutor(args.jobs) as pool:
    while order.is_active():
        ready.extend(order.get_ready())
        ready.sort(key=lambda n: (not n.startswith("A340230Checked."), len(modules[n][0]), n))
        while ready and len(pending) < args.jobs:
            name = ready.pop()
            pending[pool.submit(compile_one,name)] = name
        done,_ = wait(pending, return_when=FIRST_COMPLETED)
        for task in done:
            name = pending.pop(task)
            signatures[name], result = task.result()
            order.done(name)
            print(time.strftime("%H:%M:%S"), len(signatures), "/", len(modules), name, result, flush=True)
if "JoinedMinimum" in modules:
    print((logs/"AuditJoinedMinimum.log").read_text(), end="")
