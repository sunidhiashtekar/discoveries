# Factoring finds seven more minimum-size circuits

Construction benchmark · Independently replayed

On 75 previously solved six-input monotone functions, the baseline search matched 13 published gate counts. Factoring the function or its Boolean dual raised that to 20. All 20 circuits were checked on every one of their 64 inputs.

This is a retrospective construction test against published exact minima. The 55 misses give no lower bounds. The replay includes the sample selection rule, gate programs and links to the upstream proofs.

## Evidence

- [Reproduce the benchmark](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/monotone-construction-benchmark/README.md)
- [Inspect the circuits](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/monotone-construction-benchmark/results.json)
- [Upstream proof revision](https://github.com/open-goat/pequalnp-proofs/tree/188887411f8e7ef41e37cab73ab32f1052228a52/lean/PEqualNP/Outside)
- [README.md](../../solves/monotone-construction-benchmark/README.md)
- [cases.json](../../solves/monotone-construction-benchmark/cases.json)
- [construct.py](../../solves/monotone-construction-benchmark/construct.py)
- [replay.py](../../solves/monotone-construction-benchmark/replay.py)
- [results.json](../../solves/monotone-construction-benchmark/results.json)
- [simplify.cpp](../../solves/monotone-construction-benchmark/simplify.cpp)

[Portfolio record](https://sunidhiashtekar.com/contributions/#monotone-construction-benchmark)
