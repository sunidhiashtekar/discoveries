# Every integer greater than one recurs in the divisor-count and multiplicity walk

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](recurrence.pdf) · [LaTeX source](recurrence.tex)

The walk starts at 1. On a first visit to an integer, take its number of divisors. On its j-th visit for j ≥ 2, multiply it by j. Every integer from 2 onward occurs infinitely often. This proves the first of David James Sycamore’s A355476 conjectures. The order in which primes first appear and the predicted predecessor of each new odd prime remain open. [Original sequence](https://oeis.org/A355476)

The new step proves that some value has infinitely many visits. Multiplying the transition ratios forces high visit counts at arbitrarily large integers under the contrary assumption. Two families of prime multiples transfer enough visits to a smaller integer to give a contradiction by descent. The final propagation to every integer greater than one follows an earlier argument of jh005479-sudo. Sudharsan Rajendiran formalized the original statement. [Earlier propagation argument](https://github.com/jh005479-sudo/open-math-agents/blob/1eb04f90bc656d2cf6d5167d058c406143988d52/reductions/oeis-a355476.R1.lean#L607) · [Statement contribution](https://github.com/lefttosolve2/open-math-agents/pull/65309) · [Earlier prime-appearance work](https://github.com/lefttosolve2/open-math-agents/pull/222265)

## Replay the Lean theorem

The project checker accepted the exact source archived under Git blob `64aa4ce2a28fd8af92c4e3ebcbf1a1511d6ddd39`. Its kernel audit listed propext, Classical.choice and Quot.sound. After following the [checker setup](../../solves/left-to-solve/README.md), run from the proof archive:

```sh
python3 replay.py proofs/oeis-a355476.R1.H1.lean --checker checker --fc fc
```

[Recurrence proof](../../solves/left-to-solve/proofs/oeis-a355476.R1.H1.lean) · [Checker receipt](checker.json) · [Factorial seed and descent reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/226453)
