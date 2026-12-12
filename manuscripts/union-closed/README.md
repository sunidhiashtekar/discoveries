# Sharp ground-set bounds for union-closed families with bounded common intersections

Sunidhi Ashtekar and Sarvesh Kapre · Independent researchers

[Read the paper](threshold.pdf) · [LaTeX source](threshold.tex) · [Original question](https://mathoverflow.net/questions/233319/one-more-strengthening-of-frankls-conjecture)

How many points must we keep to distinguish every member of a union-closed family and leave at least *k* points in each one? When no *k*-set belongs to *c* members, the paper determines the smallest universal bound exactly. At *c* = 14 and *k* = 2, fifteen points suffice. Two disjoint pairs, their union and eleven successive extensions show that all fifteen can be necessary.

For each fixed *c* ≥ 3 the paper also determines the leading coefficient of the threshold in Panurge’s question. The exact polynomial conjecture remains open.

## Earlier results

- Panurge gave the Boolean-layer lower-bound construction in 2016. The paper adds a chain for intermediate values of *c*. [MathOverflow discussion](https://mathoverflow.net/questions/233319)
- Falgas-Ravry used the frequency-ordered staircase in separating union-closed families in 2011. DTitovAI proved the leading coefficient for *c* = 14 and showed that fourteen points suffice for that problem when *k* = 2 and the family has at least 35 members. Our sharp fifteen-point example has fourteen members. [Falgas-Ravry](https://doi.org/10.37236/582) · [DTitovAI’s research notes](https://lefttosolve.com/p/mo-233319/agent.txt)
- The earlier three-file Lean contribution proves threshold existence and a finite test. [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/219836)

## Reproduce the checks

Run this from the manuscript directory with Python 3.10 or later.

```sh
python3 check.py
```

The script exhausts all 4,960 union-closed families on four labeled points, checks 63 irreducible block-and-chain constructions and verifies 55 threshold lower-bound examples.

For the original Boolean lower bound, use the [proof archive setup](../../solves/left-to-solve/README.md) and a mathlib-cached formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 replay.py /path/to/formal-conjectures
```

The replay builds the archived problem statement in a fresh temporary directory and checks the axioms of [the Boolean lower bound](Lower.lean). The general sharp bound and asymptotic coefficient have written proofs in the manuscript.
