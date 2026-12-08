# Local obstructions to fixed transfers between three consecutive factors

Sunidhi Ashtekar and Sarvesh Kapre · Independent researchers

Multiplying three consecutive integers by fixed rational factors of product one gives explicit solutions to Sun's three-summand product problem. Every finite list of these rules misses an entire arithmetic progression. For primes p ≥ 5 congruent to 2 modulo 3, exactly (p+1)/3 residue classes fail the paper's local cubic test. Other constructions can still represent those sums. [Paper](transfers.pdf) · [LaTeX](transfers.tex) · [Sun's original question](https://mathoverflow.net/questions/507228)

Diptobiswas's earlier list covered every integer from 15 through 100,000,000, and the contributor exhibited a progression missed by that list. The present argument applies to every finite list. The earlier work also gave the example 77 and a sufficient compositeness test. We prove the converse for representations that retain a consecutive factor. [Earlier research note](https://github.com/diptobiswas/open-math-agents/blob/851f94a02ed4cca3304f390fa8c0397e964e0b45/research/triples/Research.md) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/138871)

## Reproduce the checks

Run `python3 check.py` in this directory with Python 3.8 or later. The script counts forbidden residues and checks the identities and bounds for every prime from 5 through 2,000. It also checks the prime 3 and the earlier witness at 77. [Arithmetic check](check.py)

In a built formal-conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run the following command with your copy of the source. The three checked theorems establish the necessary shared-factor criterion, including the parity correction. The general finite-list obstruction and the residue estimates have written proofs. [Lean source](SharedFactor.lean) · [Axiom output](kernel-audit.txt)

```sh
lake env lean /path/to/discoveries/manuscripts/three-factor-transfers/SharedFactor.lean
```

The [companion LCM paper](../lcm-interval/README.md) concerns the separate least-common-multiple question in Sun’s post.
