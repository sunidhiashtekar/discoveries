# Class-transposition orbit bounds

If all moduli have the form $d b^k$ for fixed $d,b$, a pointwise finite action of $t$ class transpositions has at most $2^t$ points in every orbit. Binary examples attain the bound. With unrestricted moduli, a finite three-generator action can have a 94-point orbit. The general bound on the order of finite three-generator groups remains open. [Paper](orbits.pdf) · [TeX](orbits.tex) · [Kohl’s original question](https://mathoverflow.net/q/113783)

Run `python3 check.py` from this directory using Python 3.8 or later. The standard-library program exhausts symbolically admissible simple words through length 20 for the three mixed-modulus swaps. Eight words survive at depth 19 and none at depth 20. It also enumerates the orbit of 9692980208 and checks the binary family for one through eight generators. The paper gives the proof for every number of generators.

[Lean proof of the finite-group common-base bound](../../solves/left-to-solve/proofs/mo-113783.R2.H1.lean) · [Reduction of the unrestricted question](../../solves/left-to-solve/reductions/mo-113783.R2.lean) · [Upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/225200)
