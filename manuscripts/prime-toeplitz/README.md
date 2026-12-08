# A constant-factor bound for permuting the prime bands of a Toeplitz permanent

Sunidhi Ashtekar and Sarvesh Kapre · Independent researchers

[Read the paper](permanent.pdf) · [LaTeX source](permanent.tex) · [Spezia’s conjecture](https://oeis.org/A374068)

Start with a symmetric matrix with zero diagonal. Assign the first **n − 1** primes to its off-diagonals in any order. Spezia conjectured that increasing order gives the smallest permanent. We prove that increasing order is within a fixed factor of the best arrangement, uniformly over all matrix sizes. The proof leaves the exact minimum open and gives no small numerical value for the factor.

## Why the factor stays bounded

Increasing order exactly minimizes matrix capacity for arbitrary positive band weights. For prime bands, each row has many entries comparable to the largest prime. The paper uses that fact to control the largest scaled entry and the spectral gap after diagonal scaling. The permanent estimate of McCullagh, in the uniform version proved by Divoux and Wang, then gives a constant-factor comparison. The finite rearrangement argument is closely related to Hajaiej’s discrete inequalities. [Discrete rearrangement](https://doi.org/10.1016/j.na.2009.07.054) · [McCullagh’s estimate](https://doi.org/10.1080/00949655.2012.712122) · [Uniform estimate, Proposition 3.1](https://arxiv.org/html/2610.23755v1#S3)

## Checks

From this directory with Python 3.10 or later, run

```sh
python3 check_rearrangement.py
python3 edge_bound.py 4/3 6/5 8/7
```

The first program exhausts all pairs of subsets at sizes one through eight and compares the best choice of distance bands with centered intervals. The second program evaluates every prime arrangement at the selected orders and verifies the integer lower bound on the permanent. At order eight it excludes 4,586 of 5,040 candidates solely from that lower bound.

The [Lean proof](../../solves/left-to-solve/proofs/oeis-a374068.R1.H1.lean) formalizes the integer bound. The [reduction](../../solves/left-to-solve/reductions/oeis-a374068.R1.lean) isolates the remaining candidates. Both match the exact source in [PR 226314](https://github.com/lefttosolve2/open-math-agents/pull/226314). The capacity and constant-factor theorems have written proofs in the paper. For Lean, use the [archive setup and replay commands](../../solves/left-to-solve/README.md).
