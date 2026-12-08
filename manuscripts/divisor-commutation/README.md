# Three simultaneous commutation identities for the sum of divisors

**Sunidhi Ashtekar and Sarvesh Kapre** · [Two-page proof](compositions.pdf) · [LaTeX source](compositions.tex)

Infinitely many integers n have the following property. Sum the divisors of n and then count its divisors, or count first and take the divisor sum. Either order gives 480. On the same integers, counting distinct prime factors in the two orders gives 6, and counting prime factors with multiplicity gives 12. For all sufficiently large X, at least cX/(log X)² integers up to X satisfy all three identities, for an absolute c > 0.

For example, n = 523,821,760 has 168 divisors and its divisor sum is 1,583,429,904. The latter has exactly 480 divisors, which also equals the sum of the divisors of 168.

The proof uses the version of Chen’s theorem that gives primes p with p+1 equal to 98 times a prime or a product of two primes. The construction uses a different multiplier in each case. Both give the same prime exponents for n and for its divisor sum. Kézér gave earlier conditional constructions for the individual equations, and Hickerson observed that Schinzel’s Hypothesis H implies infinitely many square terms of A076361. Infinitude among squares remains separate. [Kézér, §5](https://doi.org/10.5485/TMCS.2018.0443) · [Hickerson’s OEIS comment](https://oeis.org/A076361) · [Sieve theorem, p. 7](https://arxiv.org/pdf/1906.05927#page=7)

## Reproduce the arithmetic

Run `python3 check.py` from this directory. It uses only Python’s standard library to factor both table entries and independently calculate both sides of the three identities in each numerical example. The infinite count follows from the cited sieve theorem and the proof in the paper.

The Left to Solve archive also contains a checked reduction for the divisor-count equation using four multipliers and a separate proof bounding the loss from square factors. These are partial Lean results on an earlier approach. [Checked reduction](../../solves/left-to-solve/reductions/oeis-a076361.R1.lean) · [Checked square-factor bound](../../solves/left-to-solve/proofs/oeis-a076361.R1.H2.lean)
