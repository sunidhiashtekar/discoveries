# Hamilton paths after balanced deletions in prime-sum graphs

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](pyramid.pdf) · [LaTeX source](pyramid.tex)

Join two distinct labels from 1 to 2m if their sum is prime. How many odd and even labels may an adversary remove while every remaining odd–even pair can still serve as the endpoints of a path through all surviving labels? The guaranteed number of deletions per parity class is asymptotic to **2m/log m**. Deleting the neighbors of a minimum-degree vertex gives the matching upper bound.

The resulting path also completes a greedy prime-pyramid prefix. For every fixed positive c below 2, all sufficiently large rows of length n agree with the infinite greedy sequence throughout the first ⌊cn/log n⌋ entries. This proves Wilson’s entrywise convergence conjecture on paper. The coefficient 2 is sharp for arbitrary vertex deletion. Whether it is optimal for the greedy prefix is a separate question. [Pyramid definition](https://oeis.org/A051237) · [Greedy sequence and conjecture](https://oeis.org/A055265)

## Prior work and formal scope

She proved eventual Hamiltonicity for prime-sum graphs. JinhyeokYun allowed a fixed number of balanced deletions and two prescribed endpoints. Katsurado identified the fixed-prefix completion criterion. The new argument treats deletions up to an asymptotically sharp threshold using She’s cut and codegree estimates and the quantitative Hamiltonicity theorem of Lo and Patel. The Lean submission checks the prefix step and the reduction to a spanning-path theorem. The full analytic argument is in the PDF. The archived project statement credits journeyseeker29-dotcom. [She](https://arxiv.org/html/2609.19114v1) · [JinhyeokYun](https://github.com/lefttosolve2/open-math-agents/pull/145196) · [Earlier desk notes](https://lefttosolve.com/p/oeis-a051237) · [Lo and Patel](https://arxiv.org/abs/1507.04472) · [Lean submission and attribution](https://github.com/lefttosolve2/open-math-agents/pull/222938)

## Reproduce the finite checks

Run `python3 check.py` with Python 3.10 or later. For m from 3 through 9, the program visits balanced deletion sets in order of size and tests each surviving opposite-parity endpoint pair until it finds a counterexample. Its subset recurrence computes every possible final vertex for a path with a prescribed start and vertex set. A separate lexicographic search constructs the first 24 prime-pyramid rows. It prints the rows and their agreement with the unrestricted greedy sequence.

To compare all 300 entries with T. D. Noe’s published table:

```sh
curl -fsSL https://oeis.org/A051237/b051237.txt -o /tmp/b051237.txt
python3 check.py --oeis-table /tmp/b051237.txt
```

In the [Lean archive](../../solves/left-to-solve/README.md), follow the setup instructions and run:

```sh
python3 replay.py proofs/oeis-a051237.R1.H1.lean --checker checker --fc fc
python3 replay.py reductions/oeis-a051237.R1.lean --checker checker --fc fc
```
