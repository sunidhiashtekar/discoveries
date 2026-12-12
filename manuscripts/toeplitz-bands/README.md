# Permuting the terminal bands of the path distance matrix

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](bands.pdf) · [LaTeX source](bands.tex)

Write the distances 1 through n−1 on the successive off-diagonals of a symmetric matrix with zero diagonal. For every n ≥ 48, any nontrivial reordering of the outermost 1+⌊n/30⌋ distances strictly increases its permanent. At n = 300, for example, this compares the natural order against every other arrangement of the last eleven bands. As n grows, the proof covers any fixed fraction below (13−√145)/24, about 3.99%. The unrestricted minimum is Stefano Spezia’s 2024 conjecture. [Original question](https://oeis.org/A085807)

The proof sums the weight of every way to insert a deleted row and column into a matching. Rearrangement bounds this sum using the distances in increasing and decreasing order. The resulting estimate on neighboring cofactors forces the expected number of edges on each successive outer band to strictly decrease.

## Earlier work and scope

Project contributor qtyan0721 proved the comparison for reversal of the middle bands and identified the outermost swap as a further question. Our December 7 argument covered the last max(2,1+⌊n/152⌋) bands for n ≥ 7. The stronger strict bounds in this manuscript have a written proof. The archived Lean files establish the earlier terminal-score bound and the weighted reduction. Our separate prime-band paper treats capacity and a constant-factor comparison for prime weights. A December 8 search of the original OEIS entry, its linked paper and the project record located the earlier results listed here. [Project notes](https://lefttosolve.com/p/oeis-a085807) · [Lean proof](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/left-to-solve/proofs/oeis-a085807.R2.H1.R1.H1.lean) · [Weighted reduction](https://github.com/lefttosolve2/open-math-agents/pull/219832) · [Prime-band paper](https://github.com/sunidhiashtekar/discoveries/tree/main/manuscripts/prime-toeplitz)

## Reproduce the finite checks

Run `python3 verify.py` with Python 3.10 or newer. The script uses the standard library. It checks every band assignment at orders 3 through 7, computes band scores by two independent enumerations, and tests every double deletion at orders 5 through 7. It also checks the exact sufficient inequality at the innermost claimed band for each order from 48 through 10,000. The all-order argument appears in the paper.
