# Adding one term cuts a Boolean circuit from 11 gates to 8

Lean proof collection · Locally checked

A seven-input Boolean function B needs 11 gates. B OR (x₃ AND x₆) needs only eight, while B OR (x₂ AND x₄ AND x₅) needs twelve. Locally checked Lean proofs establish the exact minimum for all 16 ways to include four optional terms.

In the eight-gate construction, two branches share x₄ AND x₅. The matching lower bound rules out seven gates even when wires can be reused. The full family also covers input permutations and Boolean duals. The two 11-gate endpoint submissions received upstream checker credit and closed without a merge. Inputs are numbered from zero.

## Evidence

- [See the circuit and all 16 gate counts](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/circuits/highlights/seven-input-family/README.md)
- [Read the exact-minimum theorem](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/circuits/highlights/seven-input-family/CompleteProfile.lean)
- [Proof bundle](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/circuits/seven-input-family.zip)
- [Collection contents](https://github.com/sunidhiashtekar/discoveries/blob/main/catalog/bundles/seven-input-family.md)
- [Mask 0 checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/121145#issuecomment-7362891806)
- [Mask 15 checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/120215#issuecomment-7362753513)
- [seven-input-family.zip](../../solves/circuits/seven-input-family.zip)
- [README.md](../../solves/circuits/highlights/seven-input-family/README.md)
- [CompleteProfile.lean](../../solves/circuits/highlights/seven-input-family/CompleteProfile.lean)
- [ElevenGateFamily.lean](../../solves/circuits/highlights/seven-input-family/ElevenGateFamily.lean)

[Portfolio record](https://sunidhiashtekar.com/contributions/#seven-input-family)
