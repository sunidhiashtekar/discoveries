# Class 110 of the inversion-sequence conjecture

The original avoidance classes of 101, 102, 110 and 021, 100, 101 both
have central binomial size at every positive length. Each contains the
empty sequence at length zero. See [Conjecture 2(1)](https://doi.org/10.37236/11603).

The left-hand proof partitions the legal next values into gaps starting
at already-seen values. Labeled branching preserves every available
choice, and a kernel substitution solves the continuation series.
The right-hand proof counts continuations by whether a late zero can
still occur. Removing such a zero preserves the positive-choice count,
which yields the same central binomial formula.

[Manuscript](https://github.com/sunidhiashtekar/discoveries/blob/5dcf1a18a087901dd41e28f9b25ac5b787a24c90/solves/inversion-gap-count/class-110.pdf)
| [Proved declarations](Class110Solution.lean)
| [Independent challenge](Challenge.lean)

The project is pinned to Lean 4.36.0 and Mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With Elan installed, run:

    lake exe cache get
    lake build
    lake env leanchecker Class110Solution

On Linux, run the independent statement comparison with:

    lake comparator --config=comparator.json --paranoid

The Apache 2.0 license applies to the Class 110 Lean development in this
snapshot. The separate Class 110 manuscript is available under CC BY 4.0.
