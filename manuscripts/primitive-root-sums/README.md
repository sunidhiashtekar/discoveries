# Primitive roots with an ordinary sum and a primitive product

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](sums.pdf) · [LaTeX source](sums.tex)

For every prime p > 13 there are positive integers A < B with A+B < p such that A, B, A+B and AB(A+B) are all primitive roots modulo p. For p = 17 one can take A = 3 and B = 7. The result gives a computer-assisted proof of Zhi-Wei Sun’s conjecture. [Original OEIS question](https://oeis.org/A260947)

The earlier proof by i-kacba found a triple over the finite field and removed the carry when p ≡ 1 modulo 4. The manuscript gives a Jacobi-sum proof of the field step and controls the carry for primes congruent to 3 modulo 4. Within any orbit of admissible scalings, the fraction giving ordinary addition tends uniformly to one half. The finite remainder consists of 362,240 primes with explicit witnesses. The largest prime in that calculation is 560,566,569,913,351, for which 11 and 44 work. The general proof consists of the written argument and the finite certificate. The project has also checked separate analytic reductions and finite subproblems. [Earlier modular proof](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a260947.R1.lean) · [Project record](https://lefttosolve.com/p/oeis-a260947)

## Replay the certificate

Use Python 3.10 or newer and python-flint 0.9.0. Run from this directory:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python verify.py
```

The verifier works offline after installation. It rebuilds all 76 dyadic bands using rational arithmetic, regenerates 11,937 progressions, and takes their union in the required congruence class. It checks the four multiplicative orders for all 362,240 prime witnesses and checks compositeness for the other 1,428,369 moduli. The manuscript explains why pruning a branch proves the entire branch.

The [compressed witness table](witnesses.txt.gz) contains one prime and two summands per row. The [progression generator](cover.py) and [independent arithmetic verifier](replay.py) are included. To repeat the witness search itself, a C++17 compiler supporting 128-bit integers is needed. In a writable temporary directory, using the absolute path to this folder as PAPER, run:

```sh
python3 "$PAPER/cover.py" progressions.txt
c++ -O3 -std=c++17 "$PAPER/witnesses.cpp" -o witnesses
./witnesses progressions.txt regenerated.txt
gzip -dc "$PAPER/witnesses.txt.gz" | cmp - regenerated.txt
```

The SHA-256 of the uncompressed table is `8fb08bf7032df43f72ed46433ed5aa6baee5e3af4e0e6115ce6dee106aee9eb3`. The progression file has SHA-256 `7d97cd34476057f42c857a51bddf1e7341550a432ebc682e3a53d1f99e5f0436`.
