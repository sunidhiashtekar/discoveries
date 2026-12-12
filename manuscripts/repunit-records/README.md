# The twenty-fourth record for distinct prime factors of decimal repunits

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](records.pdf) · [LaTeX source](records.tex)

The 840-digit number consisting entirely of ones has 73 distinct prime factors. It sets the 24th strict record. The previous record was 63 factors at index 660. The calculation excludes every intervening index and proves the next record lies between 961 and 1260 inclusive. Chai Wah Wu predicted 840 and 73 in 2019. [Record indices](https://oeis.org/A328899) · [Record scores](https://oeis.org/A095371)

Wu’s rank-27 predictions cannot both hold. The index prediction gives 1980 and the score prediction requires at least 107 prime divisors. The 1980-digit repunit has exactly 106. This incompatibility was previously noted by csjune. The paper verifies it independently. [Earlier observation](https://lefttosolve.com/p/oeis-a328899)

## Reproduce the calculation

Use Python 3.10 or later and python-flint 0.9.0. Run from this directory:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python verify.py
```

The verifier runs offline after installation. It checks 959 cyclotomic components, reconstructs the 24 strict records, and tests the complete listed factorizations at 1260 and 1980. It generates the product of all primes through 100 million and checks a gcd with every residual collectively. The most expensive step excludes small factors of a 306-digit composite at index 800 by multiplying terms of a progression. Progress is printed every 50 component orders.

The [compressed input](components.json.gz) contains candidate divisors, multiplicative-order witnesses and trial endpoints. The verifier checks the divisors by exact division, certifies primes, verifies the modular order conditions and recomputes the progression gcds. The arithmetic uses [block_product.py](block_product.py). The input factors originated in Granlund’s base-ten factor tables and saved FactorDB factorizations. [Minus table](https://gmplib.org/~tege/fac10m.txt) · [Plus table](https://gmplib.org/~tege/fac10p.txt) · [FactorDB](https://factordb.com/)

The project checker accepted the endpoint and reduction files. The numerical exclusions between consecutive records use Python and FLINT. [Record-index Lean PR](https://github.com/lefttosolve2/open-math-agents/pull/220900) · [Record-score Lean PR](https://github.com/lefttosolve2/open-math-agents/pull/220780)
