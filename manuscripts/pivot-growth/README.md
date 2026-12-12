# Checking strict local maximality for five-by-five complete pivoting

Sunidhi Ashtekar and Sarvesh Kapre certify that the matrix corresponding to Chen, Edelman and Urschel’s degree-61 candidate is a strict local maximum after fixing its upper-left entry to one. The certificate allows every admissible pivot order. The global maximum is open. [Manuscript](pivots.pdf) · [TeX](pivots.tex) · [Original paper](https://doi.org/10.1093/imanum/drag039)

From this directory, install python-flint into a virtual environment and run the verifier with Python assertions enabled. The run used Python 3.14 and python-flint 0.9.0.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python local_maximum.py ../../solves/left-to-solve/inputs/3541181ef04137081f616099f8438f8f761304ec/arxiv-2602.20390.lean
```

The first five lines give 14, 5, 4, 4 and 1 entries tied for the pivot. The next calculation checks all 40 surviving complete pivot orders. Four attain the isolated root. For each of these four orders the program checks 23 strictly decreasing derivatives and a free-coordinate curvature enclosed in (−1.013, −1.012).

The two compressed data files contain rational polynomials for the matrix and its tangent. The verifier checks the polynomial coefficients against the archived upstream statement. [Root-isolation proof](../../solves/left-to-solve/proofs/arxiv-2602.20390.R2.H1.lean) · [Rational-density proof](../../solves/left-to-solve/proofs/arxiv-2602.20390.R2.H2.lean)
