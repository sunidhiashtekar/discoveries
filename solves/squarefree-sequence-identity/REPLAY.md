# Why two OEIS sequences agree at squarefree indices

Recorded as settled elsewhere · 2026-12-01

The review identifies a shared source for A006571 and A366450: an elliptic curve of conductor 11. A factorization over the primes reduces the comparison to local coefficients. The accompanying Lean file counts 10 affine points at 11 and checks that its coefficient is 1.

Three reviewers confirmed the report. The general argument uses published modularity results. The Lean certificate covers the exceptional prime 11.

## Source and attribution

Sunidhi Ashtekar authored the evidence report and Lean checks at 11. The report credits minimumnz’s earlier reduction, the original conjecture by Mats Granvik, and the published curve and modular-form identification.

The author’s public companion file is reproduced here at her request. Its publication at the pinned commit is linked below. Repository terms and original notices remain with their respective authors.

- [Upstream submission](https://github.com/lefttosolve2/open-math-agents/issues/138277)
- [Upstream confirmation tally](https://github.com/lefttosolve2/open-math-agents/issues/138277#issuecomment-7269361138)
- [Original conjecture](https://oeis.org/A366417)
- [Curve 11.a3](https://www.lmfdb.org/EllipticCurve/Q/11/a/3)
- [Earlier reduction by minimumnz](https://github.com/lefttosolve2/open-math-agents/pull/112428)
- [Pinned Lean source](https://github.com/sunidhiashtekar/open-math-agents/blob/1987e1966b0e7769ff355a0d6757d8e112e96e9c/research/LevelEleven.lean)
- [Pinned definition of the problem](https://github.com/lefttosolve2/open-math-agents/blob/9ffcb873009faa55b2bd7643786e4d6bb9d8439f/statements/oeis-a366417.lean)

SHA-256 of `LevelEleven.lean` is `2becae15a4f7faebafa9e8e477ddd1f79c2b8246d89e0bb90961cb4f1e9aaab9`.

## Reproduce the check

Run these commands from this folder with Git, Python 3, Elan and Lake available. Allow disk space for the pinned Lean environment and mathlib cache.

```sh
certificate="$PWD/LevelEleven.lean"
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/9ffcb873009faa55b2bd7643786e4d6bb9d8439f/statements/oeis-a366417.lean -o OMAStatements/S_oeis_a366417.lean
shasum -a 256 OMAStatements/S_oeis_a366417.lean
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a366417.olean OMAStatements/S_oeis_a366417.lean
lake env lean "$certificate"
```

Expected SHA-256 of the imported problem statement: `f7104e2455df717a81ae4471dc8bf3201e3933f0dbb08fa92ccc762c106ef1d7`. Upstream puzzle statements use a placeholder for the open claim. The attached certificate uses the definitions and does not rely on a proof of that claim.

## Verification on 6 December 2026

The archived source compiled with Lean 4.33.1. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations. To repeat the audit, append these commands to a temporary copy of the source and compile it in the same environment.

```lean
#print axioms LevelEleven.bad_prime_identity
```
