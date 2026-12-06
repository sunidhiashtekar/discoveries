# Counting paths in an inversion-sequence gap tree

Lean theorem and finite enumeration · Locally reproduced

An abstract tree that arises in the study of pattern-avoiding inversion sequences has exactly binomial(2k, k) choice paths of length k. Its first five path counts are 1, 2, 6, 20 and 70. Lean verifies the formula for every nonnegative k.

A separate enumeration checks the original pattern sets of Callan, Jelínek and Mansour through length 14. At that length the two Class 110 sets each give 10,400,600 sequences. Proving that the tree counts the original sequences at every length remains open in this work.

Authors: Sunidhi Ashtekar.

## Evidence

- [Read the theorem and replay](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/inversion-gap-count/REPLAY.md)
- [Inspect the Lean source](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/inversion-gap-count/Class110GapFormula.lean)
- [Original conjecture](https://doi.org/10.37236/11603)
- [Class110Counting.lean](../../solves/inversion-gap-count/Class110Counting.lean)
- [Class110FormalRecurrence.lean](../../solves/inversion-gap-count/Class110FormalRecurrence.lean)
- [Class110GapFormula.lean](../../solves/inversion-gap-count/Class110GapFormula.lean)
- [Class110Kernel.lean](../../solves/inversion-gap-count/Class110Kernel.lean)
- [REPLAY.md](../../solves/inversion-gap-count/REPLAY.md)
- [check.py](../../solves/inversion-gap-count/check.py)

[Portfolio record](https://sunidhiashtekar.com/contributions/#inversion-gap-count)
