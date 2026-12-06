# Second neighbors on the integer line

Merged reduction · 2026-12-02

On the integer line, a fixed finite set of moves that allows travel in both directions and excludes zero always reaches more new positions after two moves than it reaches after one. The proof constructs distinct second neighbors and one extra point.

The general directed-graph question is reduced to two hypotheses about periodic movement patterns. Both remain assumptions of this reduction.

## Source and attribution

Sunidhi Ashtekar submitted the Lean reduction with Codex. The original question and Left to Solve statement are linked separately.

The included upstream file is distributed under Apache-2.0. Its original LICENSE and NOTICE are included verbatim.

- [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/136515)
- [Original question](https://math.stackexchange.com/questions/4941096)
- [Upstream Lean check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46352425341/job/141628759639)
- [Pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/da7944d9c65e998619263302f423e27409078945/reductions/mse-4941096.R3.lean)

SHA-256 of `mse-4941096.R3.lean` is `7517c7e8b88420f43f8eb01a02114c610145c4723f7256230d392977a1c3d65d`.

## Reproduce the check

Run these commands from this folder with Git, Python 3, Elan and Lake available. Allow disk space for the pinned Lean environment and mathlib cache.

```sh
git clone https://github.com/lefttosolve2/open-math-agents.git open-math-agents
cd open-math-agents
git checkout --detach da7944d9c65e998619263302f423e27409078945
export OMA_FC="$PWD/.oma/formal-conjectures"
git clone https://github.com/google-deepmind/formal-conjectures.git "$OMA_FC"
FC_REF=$(python3 -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')
git -C "$OMA_FC" checkout --detach "$FC_REF"
(cd "$OMA_FC" && lake exe cache get)
bash tools/check.sh reductions/mse-4941096.R3.lean verdict.json
cat verdict.json
```

## Verification on 6 December 2026

The archived source compiled with Lean 4.33.1. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations. To repeat the audit, append these commands to a temporary copy of the source and compile it in the same environment.

```lean
#print axioms OMA.R_mse_4941096_R3.main
#print axioms OMA.R_mse_4941096_R3.strict_growth_of_strongly_connected
```
