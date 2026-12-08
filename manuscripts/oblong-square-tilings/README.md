# How many distinct oblongs make a square?

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](oblongs.pdf) · [LaTeX source](oblongs.tex) · [Figure source](boards.tex)

Seven rectangles of different sizes (k × (k+1)) can tile a square. Six never suffice. With seven pieces, only sides 16 and 22 work, with four layouts each up to rotation and reflection. With eight pieces there are 22 possible sets of tile sizes and 62 layouts. If every cut must go all the way across the current rectangle, the minimum rises to nine, at sides 30 and 50.

Two squares that share no tile size need at least 15 pieces in total, or 21 under the full-cut rule. Both bounds are attained. These constructions allow gaps in the sequence of sizes. Whether two or more squares can use every size from 1 through some N remains open. [Recamán’s original question](https://mathoverflow.net/questions/314229)

Friedman published examples of the 16- and 22-square in 2012. The paper classifies all layouts at orders seven and eight without an upper bound on the square side. The enumeration uses exact rational arithmetic, followed by an independent placement check. The Lean contribution covers the reduction between coordinates and bounded paths. [Friedman’s examples](https://erich-friedman.github.io/mathmagic/0512.html) · [Related oblong dissections](https://vamshij.com/research/almost-square-tilings/) · [Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/224409)

## Reproduce the results

Run in this directory with Python 3.10 or later. The classification uses the standard library.

```sh
python3 verify.py
```

The verifier enumerates level graphs, reconstructs placements, checks the symmetry counts and compares inventories for disjoint boards. It also enumerates slicing profiles through eleven pieces and independently reconstructs cut trees for the two-square witness. [Coordinate witnesses](witnesses.json) · [Eight-piece inventories and counts](eight-pieces.json)

A separate packing experiment excludes six fixed residual inventories from 7MianK’s proposed construction at N = 51. To inspect the recorded outcomes, run `python3 strips.py`. To check the geometry against the original data, use `python3 strips.py --archive /path/to/archive.zip` with the evidence ZIP in the linked revision. To repeat an exhaustive search, compile the solver and choose a case from 0 through 5. Omitting `--case` repeats all six. These runs visit hundreds of millions to billions of nodes. [Pinned source data](https://gist.github.com/7MianK/f5ac5effb588aab5651e6bc2a795cbfb/2114b1904fa13d64b6b0ac93a87a7a2e9274e319) · [Recorded outcomes](fixed-strip-results.json)

```sh
c++ -O3 -std=c++20 projections.cpp -o /tmp/oblong-projections
python3 strips.py --solver /tmp/oblong-projections --case 4
```
