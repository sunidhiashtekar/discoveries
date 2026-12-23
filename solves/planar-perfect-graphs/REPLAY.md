# A proposed obstruction to 5-connected planar perfect graphs

Review credited · 2026-11-30

Sunidhi Ashtekar used Hsu’s decomposition to explain why no 5-connected planar graph can be perfect. Her two Lean lemmas prove a neighborhood bound and a conditional criterion for bipartiteness. The full deduction uses the published decomposition and a planar embedding argument.

Ming-Chih Kao published a face-parity proof on November 28, two days before Sunidhi’s report. Left to Solve merged taka12167’s Lean formalization on December 11. On December 22, the report closed with two confirmations. The review tally credits Sunidhi Ashtekar, Cameron-Lyons and drdedge for identifying the result as already known.

## Source and attribution

Licheng Zhang posed the question. Wen-Lian Hsu proved the decomposition theorem. Sunidhi contributed the review and two Lean lemmas. The formalization credit belongs to taka12167.

The author’s public companion file is reproduced here at her request. Its publication at the pinned commit is linked below. Repository terms and original notices remain with their respective authors.

- [Upstream submission](https://github.com/lefttosolve2/open-math-agents/issues/137361)
- [Kao’s earlier proof, November 28](https://zenodo.org/records/24622342)
- [Merged Lean proof by taka12167](https://github.com/lefttosolve2/open-math-agents/pull/251252)
- [Review of the Hsu argument](https://github.com/lefttosolve2/open-math-agents/issues/137361#issuecomment-7952534747)
- [Review identifying the earlier proof](https://github.com/lefttosolve2/open-math-agents/issues/137361#issuecomment-7970053215)
- [Known result and Lean formalization](https://lefttosolve.com/p/mo-475406)
- [Final review tally and credit](https://github.com/lefttosolve2/open-math-agents/issues/137361#issuecomment-7269354085)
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
