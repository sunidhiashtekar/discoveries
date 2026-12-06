# A proposed obstruction to 5-connected planar perfect graphs

Open community review · 2026-11-30

Sunidhi used Wen-Lian Hsu’s decomposition of planar perfect graphs to propose a negative answer to a question of Licheng Zhang. Two Lean lemmas establish a neighborhood bound in a transitive orientation and a conditional route to bipartiteness.

The full deduction depends on the published decomposition and embedding arguments. The review has zero of two qualifying confirmations. Two readers offered partial checks.

## Source and attribution

Sunidhi Ashtekar authored the review and two orientation lemmas. Licheng Zhang posed the question. The underlying decomposition theorem is Wen-Lian Hsu’s.

The author’s public companion file is reproduced here at her request. Its publication at the pinned commit is linked below. Repository terms and original notices remain with their respective authors.

- [Upstream submission](https://github.com/lefttosolve2/open-math-agents/issues/137361)
- [Upstream confirmation tally](https://github.com/lefttosolve2/open-math-agents/issues/137361#issuecomment-7269354085)
- [Partial review of the deduction](https://github.com/lefttosolve2/open-math-agents/issues/137361#issuecomment-7311751817)
- [Original question](https://mathoverflow.net/questions/475406)
- [Hsu’s decomposition theorem](https://doi.org/10.1145/23005.31330)
- [Pinned Lean source](https://github.com/sunidhiashtekar/open-math-agents/blob/e8e1d9df1f6b2360e121db86118c63150f9aa6aa/research/PlanarPerfect.lean)

SHA-256 of `PlanarPerfect.lean` is `622f766cc187594d36d54736bc7e4eaa93681b739365746a599174eac2cd0742`.

## Reproduce the check

Run these commands from this folder with Git, Python 3, Elan and Lake available. Allow disk space for the pinned Lean environment and mathlib cache.

```sh
certificate="$PWD/PlanarPerfect.lean"
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean "$certificate"
```

## Verification on 6 December 2026

The archived source compiled with Lean 4.33.1. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations. To repeat the audit, append these commands to a temporary copy of the source and compile it in the same environment.

```lean
#print axioms PlanarPerfect.middle_degree_le
#print axioms PlanarPerfect.bipartite_of_transitive_orientation
```
