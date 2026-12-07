# Ranks of integers with prescribed prime support

[Read the preprint](ranks.pdf) · [LaTeX source](ranks.tex)

For a positive integer m, count the positive integers up to m whose prime factors all divide m. At six times a prime, 30 is the largest missing count. The finite obstruction is the prime-free interval [32, 36). The paper uses published estimates and a continued-fraction calculation to cover every rank above 30.

For least representatives of unrestricted ranks, the number of distinct prime factors tends to infinity. Among squares of products of two distinct primes, 36 alone is a least representative. The total number of powerful least representatives remains open.

Run these commands in this directory with Python 3 and its standard library.

```sh
python3 verify.py
python3 verify-semiprime-squares.py
```

The first script uses exact rational arithmetic for 86 approximation intervals and tests the finite prime intervals for ranks 30 through 235. The second checks witnesses for 1,519 ranks, the 288 semiprime squares through one million and 19 further exclusions. The two data files must be alongside the second script. Michael De Vlieger supplied the sequence and the original table of first occurrences. [A380483](https://oeis.org/A380483) · [A384004](https://oeis.org/A384004)

The general proofs in the paper use published analytic results. The archive has a Lean reduction for each original question. [Six-times-a-prime reduction](../../solves/left-to-solve/reductions/oeis-a380483.R1.H2.R1.H2.R1.lean) · [Least representative reduction](../../solves/left-to-solve/reductions/oeis-a384004.R1.lean) · [Pinned checker](../../solves/left-to-solve/README.md)
