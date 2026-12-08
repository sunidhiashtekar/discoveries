# An occupation-time gap for Brownian exit criteria

**Sunidhi Ashtekar and Sarvesh Kapre** · [Manuscript](occupation.pdf) · [LaTeX source](occupation.tex)

Before leaving a bounded domain, standard Brownian motion started in an inner set must spend time outside that set. If its distance to the boundary is ρ in dimension d, this outside time has mean at least ρ²/(4d). When the path reaches distance ρ/2 from the boundary, the ball of radius ρ/2 around its location fits entirely in the gap. Its mean exit time from that ball gives the bound.

This makes conditions (3.4) and (3.5) of Hernández-Hernández and Padilla-Longoria’s Theorem 3.1 incompatible when the nonempty inner region is compactly contained in the domain. One condition bounds the entire mean lifetime above. The other requires the mean time in the inner region to exceed a threshold at least as large. The obstruction concerns this existence criterion. [Source preprint, p. 6](https://arxiv.org/pdf/2309.13663#page=6)

For their three-dimensional spherical shell with radii a and b, the maximizing radius c is the cube root of ab(a+b)/2. Equation (4.3) gives the maximum (a²+ab+b²)/3 − c². At fixed thickness w=b−a, this decreases strictly as the inner radius grows, ranging between the sharp limits w²/4 and w²/3. Both this archive and bigdegenenergy’s earlier public PR contain a disproof of the printed formula at radii 1 and 2. [Source preprint, p. 10](https://arxiv.org/pdf/2309.13663#page=10) · [Project PR](https://github.com/lefttosolve2/open-math-agents/pull/227905)

## Reproduce the formal checks

The [corrected maximum](CorrectedMaximum.lean) covers all positive inner and outer radii. [OccupationGap.lean](OccupationGap.lean) proves the power-bound contradiction given a strict gap, and the rational formula, strict monotonicity and endpoint inequalities for the shell profile. The Brownian stopping-time estimate itself is proved in the manuscript. The [separate project disproof](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/left-to-solve/proofs/arxiv-2309.13663.lean) checks the original formal statement.

With Git and elan installed, from this directory run the following in a shell. The cache download supplies compiled mathlib dependencies. The last two commands should exit successfully.

```sh
paper_dir="$PWD"
git clone https://github.com/leanprover-community/mathlib4.git mathlib4-annulus
cd mathlib4-annulus
git checkout 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get
lake env lean "$paper_dir/CorrectedMaximum.lean"
lake env lean "$paper_dir/OccupationGap.lean"
```

The pinned mathlib commit uses Lean 4.33.1. We checked both files in that environment.
