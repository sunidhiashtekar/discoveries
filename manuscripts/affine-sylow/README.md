# Affine counterexamples to a Sylow subgroup question

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](sylow.pdf) · [LaTeX source](sylow.tex)

C. Simon asked whether an unusually large irreducible character forces a finite group to have a normal abelian Sylow 2-subgroup. The answer is **no**. The affine group on the plane over the four-element field has order 2,880 and greatest character degree 45, its odd part. The square of 45 exceeds half the order. Its Sylow 2-subgroups contain a shear and a translation that fail to commute. [Original question](https://mathoverflow.net/q/304012)

In every dimension d ≥ 2, the affine group over every field with q = 4, 8, 16, … elements satisfies Simon’s two numerical conditions. Its Sylow 2-subgroups have nilpotency class exactly d. For fixed d the squared-degree-to-order ratio can be arbitrarily close to 1. The paper gives a direct proof by induction. The underlying mirabolic representation is classical. The order-2,880 character and Sylow data were already tabulated. [Prasad, proof of Lemma 3.2](https://www.math.iitb.ac.in/~dprasad/dp-mod-p-2010.pdf) · [LMFDB group 2880.c](https://www.lmfdb.org/Groups/Abstract/2880.c)

## Reproduce the finite counterexample

Run `python3 verify.py` with Python 3. It enumerates all 2,880 affine transformations and computes the character on 45 signed cosets. The trace multiplicities are 1 at 45, 75 at −3, 180 at 1, and 2,624 at zero. The squared norm is one. The formal proof uses this finite example to refute the full registered statement. The family in arbitrary dimension has a written proof. [Lean proof](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/left-to-solve/proofs/mo-304012.lean) · [Upstream PR 227575](https://github.com/lefttosolve2/open-math-agents/pull/227575) · [Lean replay guide](https://github.com/sunidhiashtekar/discoveries/tree/main/solves/left-to-solve)
