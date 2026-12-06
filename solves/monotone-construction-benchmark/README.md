# Finding small circuits by factoring monotone truth tables

On 75 previously solved six-input Boolean functions, the baseline search constructed a circuit within the published gate budget for 13 functions. Factoring the minimal true rows of a function or its Boolean dual recovered seven more. The combined search reached 20 of 75 budgets. Each saved circuit gives the correct output on all 64 inputs.

The sample consists of the first 75 distinct monotone truth tables, in descending assignment-number order, with between 10 and 54 true rows inclusive in the historical six-input index. It is a retrospective test on this sample. The upstream theorems supply the reference gate counts. An unsuccessful search gives no lower bound.

## Seven additional matches

| Upstream reference | Gate budget | Circuit length |
| --- | ---: | ---: |
| [L-meta-79838](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79838__k11.lean) | 11 | 11 |
| [L-meta-79827](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79827__k11.lean) | 11 | 11 |
| [L-meta-79819](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79819__k9.lean) | 9 | 9 |
| [L-meta-79783](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79783__k11.lean) | 11 | 11 |
| [L-meta-79782](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79782__k12.lean) | 12 | 12 |
| [L-meta-79775](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79775__k9.lean) | 9 | 9 |
| [L-meta-79565](https://github.com/open-goat/pequalnp-proofs/blob/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside/V_meta_79565__k12.lean) | 12 | 12 |

## How to reproduce the counts

Run these commands from this directory. The complete replay uses Python 3.10 or later and a C++17 compiler. It builds the simplifier in a temporary directory, tries the baseline first, then applies the additional method to each miss. The Python-only check evaluates the saved witnesses.

```sh
python3 -B replay.py
python3 -B replay.py --witnesses-only
```

[Cases](cases.json) fixes the sample, truth tables, budgets, upstream commit and theorem blob hashes. Bit r of a hexadecimal truth table is the output on input row r, with the least significant bit of r representing the first input. [Results](results.json) gives the gate program and method for each case. The six input wires have indices zero through five. Later wires hold previous gate outputs. The opcodes 0, 1 and 2 mean AND, OR and NOT.

The [Python constructor](construct.py) and [one-gate simplifier](simplify.cpp) reproduce the historical construction search. The additional method factors the minimal true rows of a monotone function and also tries its dual. Identical intermediate expressions can share a gate. [The replay](replay.py) checks the output of each resulting circuit on each input independently.

[Upstream proof revision](https://github.com/open-goat/pequalnp-proofs/tree/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside)
