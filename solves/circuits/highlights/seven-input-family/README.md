# Adding one term cuts a Boolean circuit from 11 gates to 8

Start with the seven-input Boolean function B in [upstream PR #121145](https://github.com/open-goat/pequalnp-proofs/pull/121145). In a circuit of AND, OR and NOT gates with at most two inputs per gate and reusable wires, B needs exactly 11 gates. For B OR (x₃ AND x₆), eight gates suffice and every smaller circuit fails. Adding a different term, x₂ AND x₄ AND x₅, raises the minimum to 12. Inputs are numbered from zero.

## How eight gates suffice

Compute u = x₄ AND x₅ and v = x₄ OR x₅. The output is the OR of two branches. The first is x₆ AND ((x₂ AND v) OR u). The second is x₃ AND (u OR x₆). Both branches reuse u. This uses eight gates and depends on five of the seven inputs.

## The complete family

A mask selects which terms to OR into B. Bits 0 through 3 select x₂x₄x₅, x₃x₆, x₁x₄x₆ and x₀x₅x₆, respectively. Juxtaposition denotes AND.

| Mask | Minimum gates | Mask | Minimum gates |
| ---: | ---: | ---: | ---: |
| 0 | 11 | 8 | 11 |
| 1 | 12 | 9 | 11 |
| 2 | 8 | 10 | 10 |
| 3 | 8 | 11 | 10 |
| 4 | 12 | 12 | 11 |
| 5 | 11 | 13 | 11 |
| 6 | 10 | 14 | 11 |
| 7 | 10 | 15 | 11 |

[ElevenGateFamily.lean](ElevenGateFamily.lean) defines the family and the table of gate counts. The theorem `CompleteProfile.exact_all` in [CompleteProfile.lean](CompleteProfile.lean) pairs a construction with a matching lower bound for each of the 16 masks and each permutation of the inputs. The adjacent theorem `exact_duals` gives the same optima for their Boolean duals. The [complete collection](../../seven-input-family.zip) includes the imported modules.

The full family was checked locally in Lean. The upstream checker credited the two original endpoint submissions. Both pull requests closed without a GitHub merge. [Mask 0 checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/121145#issuecomment-7362891806) · [Mask 15 checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/120215#issuecomment-7362753513)
