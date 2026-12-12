# Spectral blocks of random two-regular graphs

At half the rows and half the eigenvectors, the limiting fourth moment is **53/192**, exceeding the balanced Wachter moment by **1/384**. The paper also proves convergence in probability for individual sampled graphs, uniformly over choices within tied eigenspaces. [Paper](spectrum.pdf) · [LaTeX](spectrum.tex)

Run `python3 check.py` from this directory. The program enumerates every Bernoulli mask on cycles of lengths 6 and 10, computes the fourth trace directly, and compares it with the word expansion in the paper. Python’s standard library suffices.

The registered Lean theorem proves convergence of averaged moments. The formal statement is due to romechenko. Shubhamphal’s proof was merged upstream. Our separately archived proof and the paper distinguish the averaged theorem from the concentration and numerical fourth-moment results. [Original question](https://mathoverflow.net/q/480034) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/224882) · [Our proof](../../solves/left-to-solve/proofs/mo-480034.lean) · [Checker receipt](../../solves/left-to-solve/receipts/proofs/mo-480034.lean.json) · [Replay instructions](../../solves/left-to-solve/README.md)
