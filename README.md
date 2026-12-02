# A Lean proof package for OEIS A340230(7)

**213,536,830,501 is the smallest positive integer that begins a run of seven consecutive integers whose divisor counts double at every step.** Vioano published a complete modular Lean proof of this result on December 1, 2026. Brantly Millegan, working with OpenAI Codex, independently rebuilt Vioano’s proof and prepared this edition for the Left to Solve checker. It contains the site-format proof files, their local checker receipts, and a replay that joins them into one proof of the original theorem. [Vioano’s original proof](https://github.com/Vioano/open-math-agents/tree/8bd0871353b3fb1ba871fe1e664da9d06202c58a/notes/oeis-a340230-minimality/kernel) · [OEIS entry](https://oeis.org/A340230)

## The result

Write τ(n) for the number of positive divisors of n. A qualifying start m satisfies τ(m + i) = 2ⁱ τ(m) for each i from 0 through 6. The formal statement specifies both that the displayed integer qualifies and that every other qualifying positive integer is at least as large. [Registered Lean statement](statements/oeis-a340230.lean)

```lean
IsLeast {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a340230.Good 7 m} 213536830501
```

For M = 213,536,830,501, the factorizations give the required seven divisor counts. [Membership proof](proofs/oeis-a340230.R1.H1.lean)

| Integer | Prime factorization | Divisor count |
|---|---|---:|
| M | 213536830501 | 2 |
| M + 1 | 2 × 106768415251 | 4 |
| M + 2 | 3 × 71 × 1002520331 | 8 |
| M + 3 | 2³ × 144961 × 184133 | 16 |
| M + 4 | 5 × 31 × 347 × 1277 × 3109 | 32 |
| M + 5 | 2 × 3 × 23 × 53 × 503 × 58043 | 64 |
| M + 6 | 7 × 11 × 13 × 19 × 29 × 191 × 2027 | 128 |

For minimality, the proof excludes all starts from 1 through 213,536,830,500. It handles square and prime starts separately. A smaller nonsquare composite start would have to be congruent to 5 modulo 8 with four divisors, equal to four times an odd prime with six divisors, odd with six divisors, or even with twelve divisors. In the last two cases, the last odd integer in the run would have exactly 384 divisors. Restrictions on its prime factors and the required divisor counts of its neighbors rule out the remaining candidates. [Lower-bound reduction](reductions/oeis-a340230.R1.H2.R1.lean) · [Composite classification](reductions/oeis-a340230.R1.H2.R1.H3.R1.lean) · [Example of a certified interval split](reductions/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H2.R1.lean)

## Verification

The unmodified Left to Solve checker accepted **60 proof files and 27 reductions** locally on macOS arm64 on December 2, 2026. Each reduction proves that its hypotheses imply its parent result. Each branch ends in a checked proof. The manifest records the exact files, their prerequisites, and their checker receipts. The largest proof file is 491,958 bytes. One check took 1,836 seconds end to end, including prerequisite staging, and passed the checker’s 1,800-second compilation limit. Hosted checks run on separate hardware. [Manifest](manifest.json) · [Four-divisor check receipt](receipts/proofs--oeis-a340230.R1.H2.R1.H3.R1.H1.R1.H3.json)

A separate replay puts each leaf in its own namespace so that the site-required name `OMA.solution` can be reused. Lean then applies the reductions to those proofs and checks the resulting unconditional theorem against the exact registered type in a fresh process. The axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. [Reduction assembly](Assembly.lean) · [Joined theorem](JoinedMinimum.lean) · [Exact-type check](AuditJoinedMinimum.lean) · [Axiom report](evidence/AuditJoinedMinimum.log)

## Contributors and sources

- Jaroslav Krizek authored the OEIS sequence and conjectured the seventh value. Martin Ehrenstein supplied the value for the OEIS entry in February 2021. Sudharsan Rajendiran contributed the Lean statement used by Left to Solve. [OEIS history](https://oeis.org/A340230/internal) · [Statement contribution](https://github.com/lefttosolve2/open-math-agents/pull/51220)
- Ciphore contributed the root reduction into membership and minimality. @shakayami supplied the proof that the proposed starting value has the seven required counts. [Root reduction](https://github.com/lefttosolve2/open-math-agents/pull/99036) · [Membership proof](https://github.com/lefttosolve2/open-math-agents/pull/170777)
- @i-kacba recorded the earlier odd-square argument. Vioano supplied the minimality work and the complete modular Lean proof. @follperson contributed the revised square-start proof used in this edition. Vioano’s original source bundle is preserved here byte for byte, and its 396 modules were rebuilt from source. [Vioano’s contributions](https://github.com/lefttosolve2/open-math-agents/pull/172787) · [Revised square proof and prior-work credit](https://github.com/lefttosolve2/open-math-agents/pull/180225) · [Original source bundle](prior/A340230-lean-sources.tar.gz) · [Original proof replay result](evidence/PublishedMinimum.log)
- Brantly Millegan’s contribution with OpenAI Codex is the adaptation and partitioning for the site checker, local verification of the complete 87-file reduction tree, joined replay, and publication of this reproducible package. [Proof files](proofs/) · [Reductions](reductions/) · [Checker receipts](receipts/)

## Reproduce the checks

Use Git, Python 3.9 or later, Bash, GNU `timeout`, and elan with `lake` and `lean` on PATH. Use an open-math-agents checkout containing checker revision `5dbb53e472e0283d1df983f6aa2fb978478b9391` and a disposable formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The verifier stages Lean sources into that checkout. From the formal-conjectures directory, run `lake exe cache get` to prepare its pinned dependencies. The toolchain is Lean 4.33.1. [Checker repository](https://github.com/lefttosolve2/open-math-agents) · [Pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

Run these commands from the root of this proof package, replacing the four example paths with local directories. Choose a fresh joined-build directory for a cold replay.

```sh
shasum -a 256 -c SHA256SUMS
python3 recheck_official.py . /path/to/open-math-agents /path/to/formal-conjectures /path/to/work --verify-only
python3 recheck_official.py . /path/to/open-math-agents /path/to/formal-conjectures /path/to/work
python3 replay_joined.py . /path/to/formal-conjectures /path/to/joined-build --jobs 2
```

The first command checks the files against the checksum list. On Linux, `sha256sum -c SHA256SUMS` is equivalent. The second checks the site statement, every listed submission and receipt, and full coverage of the root. The third runs the pinned checker on each file with its prerequisites staged in order. The fourth generates the modules imported by `JoinedMinimum.lean`, builds the unconditional theorem, and audits it. A cold replay can take hours. For a short kernel check of the root reduction and membership proof, append `--only proofs/oeis-a340230.R1.H1.lean` to the third command. [Checker replay](recheck_official.py) · [Joined replay](replay_joined.py)

See the accompanying license and notice for the upstream licensing and attribution information. [License](LICENSE) · [Notice](NOTICE)
