# Tangential fixed points on odd spheres

For each positive odd dimension, a smooth embedding of the sphere has the following property. Every continuous self-map sends some point to a point with parallel tangent planes. The proof uses the sphere-degree library formalized by Jack McCarthy. [Geometric construction](AllDimensions.md) · [Source question](https://mathoverflow.net/q/220619)

The [standalone Lean package](standalone/README.md) uses Lean 4.34.1. For the local modular proof on Lean 4.33.1, clone the two source repositories and use the formal-conjectures checkout described in the main replay guide. The script pins each upstream revision, rebuilds 65 support modules, checks the generated source digests, and prints the axioms of the final theorem.

```sh
git clone https://github.com/Deicyde/hatcher-at.git hatcher
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git mathlib
python3 port/replay.py --project /path/to/fc --hatcher hatcher --new-mathlib mathlib --output sphere-replay
```

[Local verification record](port/verification.json) · [Checked reduction](../../reductions/mo-220619.R1.lean). The full theorem uses modular imports outside the single-file submission rules. The reduction and embedding subproblem have their own official checks.

EHRobinson’s [single-file submission](https://github.com/lefttosolve2/open-math-agents/pull/225258) acknowledges the same three-block embedding from the authors’ public desk note and uses a Stokes-theorem argument for nonhomotopy.
