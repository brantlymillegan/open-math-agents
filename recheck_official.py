"""Recheck the private reduction tree using the pinned, unmodified upstream checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("package", type=Path)
parser.add_argument("upstream", type=Path, help="open-math-agents repository containing the checker commit")
parser.add_argument("formal_conjectures", type=Path, help="working copy at the pinned commit with Mathlib cache")
parser.add_argument("work", type=Path, help="parent for a fresh private staging directory")
parser.add_argument("--verify-only", action="store_true", help="verify the manifest, archived verdicts and coverage")
parser.add_argument("--only", metavar="FILE", help="rerun the checker on one manifest entry and its ancestors")
args = parser.parse_args()
pack, repo, fc, work = (p.resolve() for p in (args.package, args.upstream, args.formal_conjectures, args.work))
manifest = json.loads((pack/"manifest.json").read_text())
pin = manifest["checker_revision"]
statement = "statements/oeis-a340230.lean"
root = manifest["root"]
assert root == "oeis-a340230"
files = {r["file"]: r for r in manifest["files"]}
assert len(files) == len(manifest["files"])

def sha(data):
    return hashlib.sha256(data).hexdigest()

def upstream(path):
    local = repo/path
    if local.is_file():
        data = local.read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        entry = subprocess.check_output(["git", "-C", str(repo), "ls-tree", pin, path], text=True)
        if entry and entry.split()[2] == blob:
            return data
    return subprocess.check_output(["git", "-C", str(repo), "show", pin + ":" + path])

statement_bytes = (pack/statement).read_bytes()
assert sha(statement_bytes) == manifest["statement_sha256"]
assert statement_bytes == upstream(statement)
verified = {statement}
receipts = {}
for rel, record in files.items():
    data = (pack/rel).read_bytes()
    assert len(data) == record["bytes"] <= 524288 and sha(data) == record["sha256"], rel
    raw = (pack/record["receipt"]).read_bytes()
    assert sha(raw) == record["receipt_sha256"], rel
    receipt = json.loads(raw)
    assert receipt["file"] == rel and receipt["verdict"] == "accepted" and receipt["ok"], rel
    assert receipt["polarity"] == "proof" and not receipt["errors"], rel
    assert receipt["prerequisite"] == record["prerequisite"] in verified, rel
    receipts[rel] = receipt
    verified.add(rel)

coverage = set()
def walk(node, parent):
    target = "type_of% @OMA.S_oeis_a340230.main"
    if node != root:
        rid, h = node.rsplit(".", 1)
        target = "OMA.R_" + re.sub("[^A-Za-z0-9]", "_", rid) + "." + h
    leaf = "proofs/" + node + ".lean"
    if leaf in files:
        assert files[leaf]["prerequisite"] == parent
        assert receipts[leaf]["theorem"] == "OMA.solution"
        assert receipts[leaf]["target"] == target
        coverage.add(leaf)
        return
    rid = node + ".R1"
    reduction = "reductions/" + rid + ".lean"
    assert files[reduction]["prerequisite"] == parent
    assert receipts[reduction]["type"] == "reduction"
    assert receipts[reduction]["target"] == target
    coverage.add(reduction)
    count = len(receipts[reduction]["hypotheses"])
    assert 2 <= count <= 4
    for i in range(1, count+1):
        walk(rid + ".H" + str(i), reduction)
walk(root, statement)
assert coverage == set(files)
assert manifest["leaf_count"] == sum(rel.startswith("proofs/") for rel in coverage)
assert manifest["reduction_count"] == len(coverage) - manifest["leaf_count"]
print("Verified source and receipt hashes and full root coverage for", len(files), "files.", flush=True)
if args.verify_only:
    raise SystemExit(0)
to_check = list(files)
if args.only:
    if args.only not in files:
        parser.error("unknown manifest entry: " + args.only)
    chain = []
    item = args.only
    while item != statement:
        chain.append(item)
        item = files[item]["prerequisite"]
    to_check = chain[::-1]

work.mkdir(parents=True, exist_ok=True)
stage = Path(tempfile.mkdtemp(prefix="a340230-recheck-", dir=work))
print("Private working directory:", stage, flush=True)
for subdir in ("tools", "data", "statements", "proofs", "reductions", "verdicts"):
    (stage/subdir).mkdir()
for name, expected in manifest["checker_files"].items():
    path = stage/name
    content = upstream(name)
    assert sha(content) == expected, name
    path.write_bytes(content)
    if name.endswith((".py", ".sh")):
        path.chmod(0o755)
(stage/statement).write_bytes(statement_bytes)
env = dict(os.environ, OMA_FC=str(fc))
for var in ("OMA_CHECK_GIT_SOURCE", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES"):
    env.pop(var, None)
for n, rel in enumerate(to_check, 1):
    (stage/rel).write_bytes((pack/rel).read_bytes())
    out = stage/"verdicts"/(Path(rel).stem+".json")
    subprocess.run([str(stage/"tools/check.sh"), rel, str(out)], cwd=stage, env=env, check=True)
    checked = json.loads(out.read_text())
    assert checked["verdict"] == "accepted" and checked["target"] == receipts[rel]["target"]
    print(n, "/", len(to_check), rel, "accepted", flush=True)
