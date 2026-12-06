# What the 37 merged Small Circuits proofs establish

Sunidhi Ashtekar opened 75 pull requests in the project. As of December 6, 2026, 37 had merged. Of the 38 closed without merging, 31 received checker acceptance, six stopped at intake, and one unit was retired before checking. The [full register](README.md) links each decision to its source.

| Merged proofs | Result | Examples |
| ---: | --- | --- |
| 19 | Exact minima for individual functions or matrix representations. Each proof combines a construction with a matching lower bound. | [11-gate function](https://github.com/open-goat/pequalnp-proofs/pull/146154) · [12-gate function](https://github.com/open-goat/pequalnp-proofs/pull/142452) · [13-gate matrix](https://github.com/open-goat/pequalnp-proofs/pull/140459) |
| 15 | Negation elimination for particular functions. These results compare circuits with restricted use of NOT gates for the specified targets. | [Graph function](https://github.com/open-goat/pequalnp-proofs/pull/126565) · [Inversion elimination](https://github.com/open-goat/pequalnp-proofs/pull/120636) |
| 2 | Each of two six-input functions requires at least two NOT gates. On an increasing chain of inputs, each function falls twice. | [First witness](https://github.com/open-goat/pequalnp-proofs/pull/146893) · [Second witness](https://github.com/open-goat/pequalnp-proofs/pull/146921) |
| 1 | A five-variable Boolean relation has an extra Boolean point in its affine hull modulo four. | [Counterexample and proof](https://github.com/open-goat/pequalnp-proofs/pull/128262) |

Two additional checker-accepted submissions inspired a [local study of 16 Boolean functions](../../solves/circuits/highlights/seven-input-family/README.md). That study has its own proof and evidence record.
