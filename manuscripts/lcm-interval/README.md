# Long intervals of sums with a consecutive-product least common multiple

Sunidhi Ashtekar and Sarvesh Kapre · Independent researchers

For eight terms with least common multiple 8!, every sum from 153 through 154,432 occurs. The next integer, 154,433, occurs with least common multiple 9! using 128, 81, 5, 7, 420, 2,592, 60,480 and 90,720.

For all sufficiently large orders k, the paper gives every sum from the minimum through exp(c k (log k)²) for each fixed positive c < 1/(2 log 2). The construction combines short sums of factorial divisors with an exact-length correction and overlapping intervals from successive products. When the LCM is fixed at k!, the paper characterizes the missing sums up to k·k! by a numerical semigroup. Sun's full infinite-tail conjecture for arbitrary k remains open. [Paper](intervals.pdf) · [LaTeX](intervals.tex) · [Sun’s question](https://mathoverflow.net/questions/507228)

YizhiJiao's project reduction gives the minimum and the complete cases k = 3 through 7. Our earlier Lean submission constructs a finite interval using only k!. Hughes proves the published short-divisor-sum bound used for the asymptotic result. Granville and Walker give the related classical structure theorem for iterated sumsets. [Project reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean) · [Earlier Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/221809) · [Hughes](https://math.colgate.edu/~integers/aa140/aa140.pdf) · [Granville and Walker](https://arxiv.org/abs/2006.01041)

## Reproduce the checks

Run both scripts from this directory with Python 3.9 or later. They use the standard library.

```sh
python3 check_interval.py
python3 check_fringe.py
```

The first script verifies 28,358 tuples from the earlier construction. The second compares every exact sum from the minimum through k·k! with an independent semigroup computation for k = 3 through 8. It also verifies 631,960 mixed-radix sums and 158,329 exact-length witnesses. The first missing sums with LCM fixed at k! are 16, 65, 337, 2,099, 18,853 and 154,433.

Run the following in a built formal-conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, substituting your download path. Lean checks the two padding lemmas. The asymptotic and semigroup theorems have written proofs in the paper. [Lean source](Padding.lean) · [Kernel output](kernel-audit.txt)

```sh
lake env lean /path/to/discoveries/manuscripts/lcm-interval/Padding.lean
```

The proof archive includes the official checker and pinned inputs for the earlier interval, plus both independent replay receipts. [Replay instructions](../../solves/left-to-solve/README.md) · [Reduction receipt](../../solves/left-to-solve/follow-up-receipts/reductions/mo-507228.R1.H1.R1.lean.json) · [Subproof receipt](../../solves/left-to-solve/follow-up-receipts/proofs/mo-507228.R1.H1.R1.H1.lean.json)
