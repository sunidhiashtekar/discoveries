# Class 110 of the inversion-sequence conjecture

For every positive length $n$, there are exactly $\binom{2n-2}{n-1}$
inversion sequences avoiding `101`, `102`, and `110`, and the same number
avoiding `021`, `100`, and `101`. At length zero each class contains the
empty sequence. This proves Conjecture 2(1) of Callan, Jelínek, and Mansour.
[Original problem](https://doi.org/10.37236/11603)

- [Hexagon preprint, v1](https://hexagonmath.org/2612.01523v1) · [Palomar registration, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000044&version=1)
- [Earlier manuscript draft](class-110.pdf) and [LaTeX source](class-110.tex)
- [Exact conjecture and solution](Class110Solution.lean)
- [Independent statement for Comparator](Challenge.lean)
- [Detailed proof notes](class-110-proof.md)

The left-hand enumeration uses a generating tree that tracks which values
have already appeared in the interval of legal next entries. The
formalization proves that the labeled tree enumerates exactly the
original inversion sequences, and evaluates its generating series.
The right-hand enumeration instead tracks the availability of a zero
after the first positive value.

## Replay the Lean proof

With Git and Elan installed, run these commands from this directory.
The project pins Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake build
lake env leanchecker Class110Solution
lake env lean --stdin <<'LEAN'
module

import Class110Solution

#check Class110.class110
#print axioms Class110.class110
#print axioms Class110.left_count
#print axioms Class110.right_count
LEAN
```

The axiom audit should report only `propext`, `Classical.choice`, and
`Quot.sound` for each theorem. The default build checks the solution.
Building the separate `Challenge` target prints warnings for its
three intentional statement holes. It is independent of the solution
and is provided with [Comparator settings](comparator.json).

## Reproduce the finite cross-check

Run `python3 check.py` with Python 3.9 or later. The program compares the
dynamic enumeration with direct enumeration through length seven and
checks both original Class 110 pattern sets through length 14. It also
reports finite counts for the separate Class 129 problem.

## Provenance

Sunidhi Ashtekar set and directed the research objective. OpenAI Codex
developed the counting arguments and Lean proofs, ran the checks, and
drafted the manuscript. The manuscript is a research draft pending
external review.
