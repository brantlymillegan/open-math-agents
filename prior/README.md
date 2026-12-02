# A340230(7) in Lean

The theorem `A340230.exact_minimum` proves that 213536830501 is the least positive integer from which seven consecutive divisor counts double. The entrance file is `src/FullMinimum.lean`.

The formal statement credits Sudharsan Rajendiran for the sequence and Jaroslav Krizek for the conjecture. Martin Ehrenstein added the value to the OEIS data in 2021. The proof that the candidate attains the counts comes from [shakayami's PR 170777](https://github.com/lefttosolve2/open-math-agents/pull/170777). A prior note by i-kacba recorded a proof for odd squares and exploratory numerical evidence for even squares. This package includes the checks for every smaller positive starting value. [OEIS A340230](https://oeis.org/A340230) · [First three site contributions](https://github.com/lefttosolve2/open-math-agents/pull/172787)

The source bundle includes the original Left to Solve statement, its two reductions and the modules for each finite search. The original statement file has the site's placeholder proof. The exact type of that statement is matched in `FullMinimum.lean`, whose independent proof ends with a Lean axiom audit.

## Replaying the proof

Use Python 3.9 or later, Git, and the Lean toolchain manager elan with `lake` and `lean` on PATH. The pinned project uses Lean 4.33.1.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
tar -xzf A340230-lean-sources.tar.gz
python3 A340230/replay.py formal-conjectures
```

The input archive contains Lean source only. The build reads the pinned project for Mathlib, checks one source module at a time, and keeps completed objects in `A340230/build` so interrupted runs can resume. A cold run checks several million arithmetic cases and takes hours. For a short test, pass `RunFamilies` or `PriorMembership` after the project path. The original site statement emits Lean's expected warning for its placeholder. The final theorem's audit should list `propext`, `Classical.choice` and `Quot.sound`.
