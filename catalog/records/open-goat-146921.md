# Two NOT gates are necessary for L-meta-131287

Lean submission · Merged

On four successively larger sets of active inputs, this six-input function alternates 1, 0, 1, 0. AND and OR preserve input order, and one NOT gate cannot account for both drops. Any circuit for this table therefore needs at least two NOT gates.

The Lean proof checks the increasing input masks 2, 34, 38 and 55. A second merged proof uses masks 4, 5, 7 and 55 for a different table. Each theorem establishes a lower bound on the number of NOT gates.

## Evidence

- [Pull request #146921](https://github.com/open-goat/pequalnp-proofs/pull/146921)
- [Pinned Lean source](https://github.com/open-goat/pequalnp-proofs/blob/f23c7e408e8fb4cf078c5a89d19f7102ec164127/lean/PEqualNP/Outside/L_meta_131287.lean)
- [Companion merged proof #146893](https://github.com/open-goat/pequalnp-proofs/pull/146893)
- [L_meta_131287.lean](../../evidence/small-circuits/upstream/146921/L_meta_131287.lean)

[Portfolio record](https://sunidhiashtekar.com/contributions/#open-goat-146921)
