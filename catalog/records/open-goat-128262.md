# An affine-hull counterexample modulo 4

Lean submission · Merged

For one relation on five Boolean coordinates, taking its affine hull modulo four adds a Boolean point. The Lean proof gives the extra point and the coefficients that produce it.

Encode each five-bit vector as an integer. The relation excludes 1, 3, 28 and 30. The permitted vectors 0, 4 and 5 with coefficients 1, 3 and 1 sum coordinate by coordinate to the excluded vector 1 modulo four. The coefficients also sum to one modulo four.

## Evidence

- [Pull request #128262](https://github.com/open-goat/pequalnp-proofs/pull/128262)
- [Pinned Lean source](https://github.com/open-goat/pequalnp-proofs/blob/12981e2cfcc8d8e1b6c8aa02d529b82a881bdf9f/lean/PEqualNP/Outside/L_lib_4642.lean)
- [L_lib_4642.lean](../../evidence/small-circuits/upstream/128262/L_lib_4642.lean)

[Portfolio record](https://sunidhiashtekar.com/contributions/#open-goat-128262)
