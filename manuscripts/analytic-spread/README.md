# When coordinate quotients count lost generators of a squarefree monomial ideal

Sunidhi Ashtekar and Sarvesh Kapre

For a squarefree monomial ideal, deleting variables lowers analytic spread by the number of generators they remove exactly when the fiber cone is polynomial on those generators. Even allowing arbitrary nonnegative coverage weights gives the same criterion. For any integers 0 ≤ s ≤ d, one coordinate deletion can take a radical ideal of spread d to spread s. [Paper](spread.pdf) · [LaTeX](spread.tex)

Run `python3 check.py` in this directory. It checks all 1,024 graphs and all 1,024 three-uniform hypergraphs on five labeled vertices. Exactly 533 in each family satisfy the criterion. It also checks the four-cycle obstruction and the degree-zero through degree-eight Hilbert function of a nonuniform example. The general statements have written proofs. [Verifier](check.py)

Heinzer and Kim gave the canonical quotient map. Youngsu suggested fiber cones in the original MathOverflow discussion. The archived Lean proof formalizes the resulting upper inequality, and faddat submitted an earlier proof for the same target. The paper uses the classical coverage coefficients of Chakrabarty and Huang and the rank formula discussed by Morey and Villarreal. We found no identical coordinate-deletion classification in the sources we checked. [Heinzer and Kim](https://doi.org/10.1081/AGB-120022240) · [Original discussion](https://mathoverflow.net/questions/281949/analytic-spread-of-an-ideal-after-reduction) · [Earlier formal submission](https://github.com/lefttosolve2/open-math-agents/pull/226237) · [Archived Lean proof](../../solves/left-to-solve/proofs/mo-281949.lean) · [Coverage coefficients](https://arxiv.org/abs/1205.1587) · [Rank formula](https://doi.org/10.1515/9783110250404.85)

Submitted to Archivum Mathematicum on December 7, 2026. Editorial acknowledgment is pending.
