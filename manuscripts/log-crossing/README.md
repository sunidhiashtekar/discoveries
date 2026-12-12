# Which coordinates can stay fixed in a logarithmic volume normal form?

Sunidhi Ashtekar and Sarvesh Kapre · Independent researchers

[Preprint](coordinates.pdf) · [LaTeX source](coordinates.tex) · [Exact finite checks](check.py)

Two logarithmic volume forms at a coordinate crossing can be transformed into one another while keeping specified coordinates fixed exactly when their coefficients agree after all coordinates allowed to move are set to zero. The paper constructs the transformation by integrating in one variable at a time.

For example, the coefficient **1 + xy** can be normalized to one by changing just **y**. For **1 + xy + xz + yz**, exactly two coordinates have to change. More generally, for a coefficient of the form **1 + ∑ xᵢxⱼ** indexed by the edges of a simple graph, the minimum number of changed coordinates equals the graph’s minimum vertex cover.

## Prior work and verification

- The two-axis surface example belongs to the established logarithmic normal-form theory. Pym’s Theorem 3.7 and Example 3.9 cover the unrestricted local classification. The manuscript asks which individual ambient coordinate functions may be prescribed. [Pym, 2017](https://doi.org/10.1112/S0010437X16008174) · [Kourliouros on relative logarithmic cohomology](https://doi.org/10.1016/j.matpur.2020.07.005)
- The project supplied the crossing example, and bigdegenenergy submitted a proof of the same registered statement first. Our Lean proof verifies the five registered assertions. The relative normal form and its complexity consequence have written proofs in the paper. [Original question](https://mathoverflow.net/questions/368793/logarithmic-darboux-theorem) · [Earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/226199) · [Our source](../../solves/left-to-solve/proofs/mo-368793.lean) · [Checker receipt](../../solves/left-to-solve/receipts/proofs/mo-368793.lean.json)
- From this directory run `python3 check.py` with Python 3.10 or later. It evaluates 432 full logarithmic Jacobian determinants in exact rational arithmetic and compares the minimum coordinate count with a separate graph calculation for all 1,024 labeled five-vertex graphs.
- To replay the Lean proof, follow the [archive setup](../../solves/left-to-solve/README.md), then run `python3 replay.py proofs/mo-368793.lean --checker checker --fc fc` in the archive directory.
