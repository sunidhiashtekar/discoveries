# Prime shifts and repeated large prime factors

Merged reduction · 2026-12-02

What would it take for repeatedly replacing every prime factor of k by its next prime to give 2k + 1? In the branch k = p²m with p ≥ 17 prime and at least two shifts, the proof excludes even and square cofactors and rules out inputs that are pure powers of p.

Two conditional cases remain for the cofactor: a power of a different odd prime with odd exponent, or a number with at least two distinct prime factors. The original OEIS conjecture remains outside this result.

## Source and attribution

Sunidhi Ashtekar submitted this reduction. The parent reduction by RiverMint78 supplies the prime-shift lemmas used here.

The included upstream file is distributed under Apache-2.0. Its original LICENSE and NOTICE are included verbatim.

- [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/137439)
- [Original sequence](https://oeis.org/A348511)
- [Upstream Lean check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46355193321/job/141637561580)
- [Pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/c85f8a906a39e105ab5dc754bb30025f462998ef/reductions/oeis-a348511.R1.H3.R1.lean)

SHA-256 of `oeis-a348511.R1.H3.R1.lean` is `e1348ba181a5e82d6807a647df6f1f16cf3f0dd6cb3c0de6e4a40d297a63882b`.

## Reproduce the check

Run these commands from this folder with Git, Python 3, Elan and Lake available. Allow disk space for the pinned Lean environment and mathlib cache.

```sh
git clone https://github.com/lefttosolve2/open-math-agents.git open-math-agents
cd open-math-agents
git checkout --detach c85f8a906a39e105ab5dc754bb30025f462998ef
export OMA_FC="$PWD/.oma/formal-conjectures"
git clone https://github.com/google-deepmind/formal-conjectures.git "$OMA_FC"
FC_REF=$(python3 -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')
git -C "$OMA_FC" checkout --detach "$FC_REF"
(cd "$OMA_FC" && lake exe cache get)
bash tools/check.sh reductions/oeis-a348511.R1.H3.R1.lean verdict.json
cat verdict.json
```

## Verification on 6 December 2026

The archived source compiled with Lean 4.33.1. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations. To repeat the audit, append these commands to a temporary copy of the source and compile it in the same environment.

```lean
#print axioms OMA.R_oeis_a348511_R1_H3_R1.main
```
