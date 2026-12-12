# Exact genus of the multipartite graph K(m,2,2,2)

Full Lean proof · Open PR

Submitted a proof of the exact orientable genus for every m. The construction adds two vertices and six quadrilateral faces at each step, raising the genus by two.

For m ≥ 6 the value follows from Ellingham and Stephens: the graph contains K(m,6) and is contained in the join of an independent m-set with K6, both of genus m−2. The Lean development gives explicit rotations, uses Interne52105110’s small witnesses, and checks an exceptional lower bound at m = 4 previously established by Timothy Sun. Upstream review is pending.

## Evidence

- [Proof submission](https://github.com/lefttosolve2/open-math-agents/pull/218972)
- [Original target](https://lefttosolve.com/p/mo-157894)
- [mo-157894.lean](https://github.com/sunidhiashtekar/open-math-agents/blob/b481bfb1fade6d6f103e8e657c743d0eeb7e37a4/proofs/mo-157894.lean)
- [Ellingham and Stephens on orientable genus of joins](https://www.math.vanderbilt.edu/~mne/paper/joinori/a7.pdf)

[Portfolio record](https://sunidhiashtekar.com/contributions/#multipartite-graph-genus)
