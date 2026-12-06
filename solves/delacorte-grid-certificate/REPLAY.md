# An 11 × 11 Delacorte grid certificate

Locally checked certificate · 2026-11-30

A layout published in Al Zimmermann’s Delacorte contest archive uses every label from 1 through 121. The certificate verifies its cost of 429,647 and proves that the minimum over all 11 × 11 layouts is at most that value.

The OEIS conjecture gives 429,467. This particular layout scores 180 higher, leaving the conjectured minimum open. The completed contribution is the certificate for the archived layout. It has no upstream PR or acceptance.

## Source and attribution

Lean certificate by Sunidhi Ashtekar. The arrangement is reproduced from Al Zimmermann’s Delacorte contest final report, linked in the certificate. The statement of A261176 is credited to Left to Solve contributor max-otc.

The completed author-owned certificate is published here with its original grid-source attribution. The original OEIS statement and contest report are linked as references.

- [Contest source for the grid](https://web.archive.org/web/20160120122220/http://azspcs.com/Contest/DelacorteNumbers/FinalReport)
- [OEIS question](https://oeis.org/A261176)
- [Pinned definition of the problem](https://github.com/lefttosolve2/open-math-agents/blob/9ffcb873009faa55b2bd7643786e4d6bb9d8439f/statements/oeis-a261176.lean)

SHA-256 of `DelacorteCertificate.lean` is `a7a6d629202bd58eef3c3fe923da91b2ba18e7aeb8bab68f5bb2d1eabf861ca1`.

## Reproduce the check

Run these commands from this folder with Git, Python 3, Elan and Lake available. Allow disk space for the pinned Lean environment and mathlib cache.

```sh
certificate="$PWD/DelacorteCertificate.lean"
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/9ffcb873009faa55b2bd7643786e4d6bb9d8439f/statements/oeis-a261176.lean -o OMAStatements/S_oeis_a261176.lean
shasum -a 256 OMAStatements/S_oeis_a261176.lean
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a261176.olean OMAStatements/S_oeis_a261176.lean
lake env lean "$certificate"
```

Expected SHA-256 of the imported problem statement: `4eda800772abf671b04d985e54a80f5f52d0d617aa40d91e0028a1eafa3ae9e5`. Upstream puzzle statements use a placeholder for the open claim. The attached certificate uses the definitions and does not rely on a proof of that claim.

The independent standard-library calculation reads both arrays directly from the Lean file. It checks the permutation, inverse map and pairwise weighted-distance sum. Run `python3 verify_grid.py` to print the score of 429,647.

## Verification on 6 December 2026

The archived source compiled with Lean 4.33.1. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations. To repeat the audit, append these commands to a temporary copy of the source and compile it in the same environment.

```lean
#print axioms DelacorteCertificate.archiveScore
#print axioms DelacorteCertificate.archiveUpper
```
