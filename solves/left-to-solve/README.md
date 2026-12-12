# Left to Solve proof archive

December 11, 2026 snapshot. Files in `proofs/` establish a full catalog statement or one specified subproblem. A reduction proves that its listed hypotheses suffice. The statement correction changes the formulation of a wave-equation question. Each row below identifies its scope and submission.

The archive contains 34 whole-statement files, 100 subproofs, 172 reductions and one statement correction. A whole-statement file may reproduce a known result or address only the registered portion of the source question. The [contribution report](../../manuscripts/2026-12-11-results.md) separates archive coverage, submission status and upstream attribution.

## Replay a result

Use Python 3, Git, Bash, GNU timeout and Lean's elan toolchain manager. From this directory, create two dedicated checkouts once. Allow disk space for the mathlib cache. Use a separate formal-conjectures checkout for each concurrent replay because the upstream checker stages and builds modules there.

```sh
git clone --filter=blob:none --sparse https://github.com/lefttosolve2/open-math-agents.git checker
git -C checker sparse-checkout set tools data
git -C checker checkout --detach b481bfb1fade6d6f103e8e657c743d0eeb7e37a4
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get)
python3 replay.py proofs/mo-467765.lean --checker checker --fc fc
```

Replace the first argument with any path in the table. The runner verifies the source and dependency hashes, prepares a temporary checker workspace and prints the checker verdict. The archived inputs include proposed parent reductions and corrected statements where the checked argument assumes them. A pass under those hypotheses establishes the corresponding formal claim. Upstream acceptance, merge decisions and novelty reviews are tracked independently. Original upstream credits and notices accompany the source.

For A323830 the [merged accumulator statement](https://github.com/lefttosolve2/open-math-agents/pull/51108) credits trnorga. The original proof-file header misattributes that statement. The [convergence theorem](https://github.com/lefttosolve2/open-math-agents/pull/139983) is PianothShaveck’s. Our contribution proves the two implementations agree on every finite word.

[Independent replay results](replay-status.md) · [Modular odd-sphere proof and replay](packages/tangential-odd-spheres/README.md)

## Files

| File | Scope | Upstream record |
| --- | --- | --- |
| [proofs/PierpontPrime.infinitely_many_pierpont_primes.R2.H1.lean](proofs/PierpontPrime.infinitely_many_pierpont_primes.R2.H1.lean) | Subproblem | [PR 220375](https://github.com/lefttosolve2/open-math-agents/pull/220375) |
| [proofs/arxiv-2506.22564.R1.H2.lean](proofs/arxiv-2506.22564.R1.H2.lean) | Subproblem | Local check |
| [proofs/arxiv-2602.20390.R2.H1.lean](proofs/arxiv-2602.20390.R2.H1.lean) | Subproblem | Local kernel check · [PR 226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |
| [proofs/arxiv-2602.20390.R2.H2.lean](proofs/arxiv-2602.20390.R2.H2.lean) | Subproblem | Local kernel check · [PR 226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |
| [proofs/mo-106746.R1.H1.lean](proofs/mo-106746.R1.H1.lean) | Subproblem | Local check |
| [proofs/mo-106746.R1.H2.lean](proofs/mo-106746.R1.H2.lean) | Subproblem | Local check |
| [proofs/mo-106746.R1.H3.lean](proofs/mo-106746.R1.H3.lean) | Subproblem | [PR 219675](https://github.com/lefttosolve2/open-math-agents/pull/219675) |
| [proofs/mo-113783.R2.H1.lean](proofs/mo-113783.R2.H1.lean) | Subproblem | [PR 225200](https://github.com/lefttosolve2/open-math-agents/pull/225200) |
| [proofs/mo-157894.R1.H3.lean](proofs/mo-157894.R1.H3.lean) | Subproblem | Local check |
| [proofs/mo-157894.lean](proofs/mo-157894.lean) | Full statement | [PR 218972](https://github.com/lefttosolve2/open-math-agents/pull/218972) |
| [proofs/mo-163171.lean](proofs/mo-163171.lean) | Full statement | [PR 225515](https://github.com/lefttosolve2/open-math-agents/pull/225515) |
| [proofs/mo-180636.lean](proofs/mo-180636.lean) | Full statement | Local check |
| [proofs/mo-220619.R1.H2.lean](proofs/mo-220619.R1.H2.lean) | Subproblem | Local check |
| [proofs/mo-221344.lean](proofs/mo-221344.lean) | Full statement | [PR 223904](https://github.com/lefttosolve2/open-math-agents/pull/223904) |
| [proofs/mo-221409.lean](proofs/mo-221409.lean) | Full statement | [PR 224086](https://github.com/lefttosolve2/open-math-agents/pull/224086) |
| [proofs/mo-233007.lean](proofs/mo-233007.lean) | Full statement | [PR 221101](https://github.com/lefttosolve2/open-math-agents/pull/221101) |
| [proofs/mo-233319.R1.H1.lean](proofs/mo-233319.R1.H1.lean) | Subproblem | [PR 219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |
| [proofs/mo-233319.R1.H2.lean](proofs/mo-233319.R1.H2.lean) | Subproblem | [PR 219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |
| [proofs/mo-266531.R2.H1.lean](proofs/mo-266531.R2.H1.lean) | Subproblem | [PR 219692](https://github.com/lefttosolve2/open-math-agents/pull/219692) |
| [proofs/mo-272816.lean](proofs/mo-272816.lean) | Full statement | Local check · [PR 226276](https://github.com/lefttosolve2/open-math-agents/pull/226276) |
| [proofs/mo-281949.lean](proofs/mo-281949.lean) | Full statement, analytic spread under quotients | [Local checker receipt](receipts/proofs/mo-281949.lean.json). The fiber-cone map appears in [Heinzer and Kim](https://www.math.purdue.edu/~heinzer/preprints/cone19.pdf). [faddat’s earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/226237) covers the same target. |
| [proofs/mo-292129.lean](proofs/mo-292129.lean) | Full statement | [PR 220955](https://github.com/lefttosolve2/open-math-agents/pull/220955) |
| [proofs/mo-314229.R1.H2.R1.H1.lean](proofs/mo-314229.R1.H2.R1.H1.lean) | Subproblem | [PR 224409](https://github.com/lefttosolve2/open-math-agents/pull/224409) |
| [proofs/mo-336798.R1.H2.lean](proofs/mo-336798.R1.H2.lean) | Subproblem | [PR 222850](https://github.com/lefttosolve2/open-math-agents/pull/222850) |
| [proofs/mo-354948.lean](proofs/mo-354948.lean) | Full statement against proposed correction | Local check |
| [proofs/mo-360496.lean](proofs/mo-360496.lean) | Full statement | [PR 220214](https://github.com/lefttosolve2/open-math-agents/pull/220214) |
| [proofs/mo-368793.lean](proofs/mo-368793.lean) | Full statement for a crossing divisor | [Checker receipt](receipts/proofs/mo-368793.lean.json). [Earlier competing PR](https://github.com/lefttosolve2/open-math-agents/pull/226199). |
| [proofs/mo-370527.lean](proofs/mo-370527.lean) | Full statement | [PR 138618](https://github.com/lefttosolve2/open-math-agents/pull/138618) |
| [proofs/mo-401753.R2.H2.lean](proofs/mo-401753.R2.H2.lean) | Subproblem | [PR 223090](https://github.com/lefttosolve2/open-math-agents/pull/223090) |
| [proofs/mo-428945.R1.H2.lean](proofs/mo-428945.R1.H2.lean) | Subproblem | [PR 223502](https://github.com/lefttosolve2/open-math-agents/pull/223502) |
| [proofs/mo-435078.R1.H1.lean](proofs/mo-435078.R1.H1.lean) | Subproblem | [PR 221198](https://github.com/lefttosolve2/open-math-agents/pull/221198) |
| [proofs/mo-448407.R1.H1.lean](proofs/mo-448407.R1.H1.lean) | Subproblem | [PR 225970](https://github.com/lefttosolve2/open-math-agents/pull/225970) |
| [proofs/mo-448407.lean](proofs/mo-448407.lean) | Full statement | [PR 226016](https://github.com/lefttosolve2/open-math-agents/pull/226016) |
| [proofs/mo-460867.R1.H1.lean](proofs/mo-460867.R1.H1.lean) | Subproblem | [PR 224567](https://github.com/lefttosolve2/open-math-agents/pull/224567) |
| [proofs/mo-467765.lean](proofs/mo-467765.lean) | Full statement | [PR 219683](https://github.com/lefttosolve2/open-math-agents/pull/219683) |
| [proofs/mo-478556.R1.H1.lean](proofs/mo-478556.R1.H1.lean) | Subproblem | [PR 220707](https://github.com/lefttosolve2/open-math-agents/pull/220707) |
| [proofs/mo-480034.R1.H1.lean](proofs/mo-480034.R1.H1.lean) | Subproblem | Local check |
| [proofs/mo-480034.lean](proofs/mo-480034.lean) | Full statement | Local check |
| [proofs/mo-486998.R1.H2.lean](proofs/mo-486998.R1.H2.lean) | Subproblem | [PR 222754](https://github.com/lefttosolve2/open-math-agents/pull/222754) |
| [proofs/mo-506044.R1.H2.lean](proofs/mo-506044.R1.H2.lean) | Subproblem | [PR 219825](https://github.com/lefttosolve2/open-math-agents/pull/219825) |
| [proofs/mo-506044.R3.H2.lean](proofs/mo-506044.R3.H2.lean) | Subproblem | Local check |
| [proofs/mo-507228.R1.H1.R1.H1.lean](proofs/mo-507228.R1.H1.R1.H1.lean) | Subproblem | [PR 221809](https://github.com/lefttosolve2/open-math-agents/pull/221809) |
| [proofs/mo-514729.R4.H1.lean](proofs/mo-514729.R4.H1.lean) | Subproblem | [PR 225468](https://github.com/lefttosolve2/open-math-agents/pull/225468) |
| [proofs/oeis-a030127.R1.H2.R1.H1.lean](proofs/oeis-a030127.R1.H2.R1.H1.lean) | Subproblem | [PR 223788](https://github.com/lefttosolve2/open-math-agents/pull/223788) |
| [proofs/oeis-a033188.R1.H2.R1.H1.lean](proofs/oeis-a033188.R1.H2.R1.H1.lean) | Subproblem | [PR 220068](https://github.com/lefttosolve2/open-math-agents/pull/220068) |
| [proofs/oeis-a037059.R2.H2.lean](proofs/oeis-a037059.R2.H2.lean) | Subproblem | [PR 220722](https://github.com/lefttosolve2/open-math-agents/pull/220722) |
| [proofs/oeis-a037071.R2.H1.R1.H2.lean](proofs/oeis-a037071.R2.H1.R1.H2.lean) | Subproblem | [PR 220903](https://github.com/lefttosolve2/open-math-agents/pull/220903) |
| [proofs/oeis-a051237.R1.H1.lean](proofs/oeis-a051237.R1.H1.lean) | Subproblem | [PR 222938](https://github.com/lefttosolve2/open-math-agents/pull/222938) |
| [proofs/oeis-a085807.R2.H1.R1.H1.lean](proofs/oeis-a085807.R2.H1.R1.H1.lean) | Subproblem | Local check |
| [proofs/oeis-a087485.R2.H1.lean](proofs/oeis-a087485.R2.H1.lean) | Subproblem | [PR 225769](https://github.com/lefttosolve2/open-math-agents/pull/225769) |
| [proofs/oeis-a095371.R2.H2.lean](proofs/oeis-a095371.R2.H2.lean) | Subproblem | [PR 220780](https://github.com/lefttosolve2/open-math-agents/pull/220780) |
| [proofs/oeis-a117223.R1.H1.lean](proofs/oeis-a117223.R1.H1.lean) | Subproblem | [PR 221337](https://github.com/lefttosolve2/open-math-agents/pull/221337) |
| [proofs/oeis-a133154.R1.H2.R1.H1.lean](proofs/oeis-a133154.R1.H2.R1.H1.lean) | Subproblem | [PR 221329](https://github.com/lefttosolve2/open-math-agents/pull/221329) |
| [proofs/oeis-a195307.lean](proofs/oeis-a195307.lean) | Full statement | [PR 220640](https://github.com/lefttosolve2/open-math-agents/pull/220640) |
| [proofs/oeis-a216240.R1.H2.lean](proofs/oeis-a216240.R1.H2.lean) | Subproblem | [PR 220491](https://github.com/lefttosolve2/open-math-agents/pull/220491) |
| [proofs/oeis-a229130.R1.H1.R1.H1.lean](proofs/oeis-a229130.R1.H1.R1.H1.lean) | Subproblem | [PR 221870](https://github.com/lefttosolve2/open-math-agents/pull/221870) |
| [proofs/oeis-a229130.R2.H1.lean](proofs/oeis-a229130.R2.H1.lean) | Subproblem | [PR 221939](https://github.com/lefttosolve2/open-math-agents/pull/221939) |
| [proofs/oeis-a229130.R2.H2.lean](proofs/oeis-a229130.R2.H2.lean) | Subproblem | Local check |
| [proofs/oeis-a229130.R2.H3.lean](proofs/oeis-a229130.R2.H3.lean) | Subproblem | Local check |
| [proofs/oeis-a229130.R2.H4.lean](proofs/oeis-a229130.R2.H4.lean) | Subproblem | Local check |
| [proofs/oeis-a229130.lean](proofs/oeis-a229130.lean) | Full statement | [PR 222312](https://github.com/lefttosolve2/open-math-agents/pull/222312) |
| [proofs/oeis-a253202.R2.H1.lean](proofs/oeis-a253202.R2.H1.lean) | Subproblem | [PR 222757](https://github.com/lefttosolve2/open-math-agents/pull/222757) |
| [proofs/oeis-a275344.R1.H1.lean](proofs/oeis-a275344.R1.H1.lean) | Subproblem | [PR 225648](https://github.com/lefttosolve2/open-math-agents/pull/225648) |
| [proofs/oeis-a279486.R1.H1.lean](proofs/oeis-a279486.R1.H1.lean) | Subproblem | [PR 221244](https://github.com/lefttosolve2/open-math-agents/pull/221244) |
| [proofs/oeis-a293652.R1.H1.lean](proofs/oeis-a293652.R1.H1.lean) | Subproblem | Local check |
| [proofs/oeis-a297475.R1.H1.R1.H1.lean](proofs/oeis-a297475.R1.H1.R1.H1.lean) | Subproblem | [PR 220303](https://github.com/lefttosolve2/open-math-agents/pull/220303) |
| [proofs/oeis-a309791.R2.H2.lean](proofs/oeis-a309791.R2.H2.lean) | Subproblem | [PR 221008](https://github.com/lefttosolve2/open-math-agents/pull/221008) |
| [proofs/oeis-a323830.lean](proofs/oeis-a323830.lean) | Full statement | [PR 220692](https://github.com/lefttosolve2/open-math-agents/pull/220692) |
| [proofs/oeis-a324275.lean](proofs/oeis-a324275.lean) | Full statement | [PR 220524](https://github.com/lefttosolve2/open-math-agents/pull/220524) |
| [proofs/oeis-a328556.R2.H1.lean](proofs/oeis-a328556.R2.H1.lean) | Subproblem | [PR 221151](https://github.com/lefttosolve2/open-math-agents/pull/221151) |
| [proofs/oeis-a328899.R2.H4.lean](proofs/oeis-a328899.R2.H4.lean) | Subproblem | [PR 220900](https://github.com/lefttosolve2/open-math-agents/pull/220900) |
| [proofs/oeis-a340462.R2.H1.lean](proofs/oeis-a340462.R2.H1.lean) | Subproblem | [PR 223201](https://github.com/lefttosolve2/open-math-agents/pull/223201) |
| [proofs/oeis-a350359.R2.H1.lean](proofs/oeis-a350359.R2.H1.lean) | Subproblem | [PR 222635](https://github.com/lefttosolve2/open-math-agents/pull/222635) |
| [proofs/oeis-a351538.R2.H1.R1.H1.lean](proofs/oeis-a351538.R2.H1.R1.H1.lean) | Subproblem | [PR 220223](https://github.com/lefttosolve2/open-math-agents/pull/220223) |
| [proofs/oeis-a354575.R1.H2.R2.H1.lean](proofs/oeis-a354575.R1.H2.R2.H1.lean) | Subproblem | [PR 224340](https://github.com/lefttosolve2/open-math-agents/pull/224340) |
| [proofs/oeis-a355476.R1.H1.lean](proofs/oeis-a355476.R1.H1.lean) | Every integer at least two recurs. | Project checker accepted |
| [proofs/oeis-a355476.R1.H1.R1.H1.lean](proofs/oeis-a355476.R1.H1.R1.H1.lean) | Divisor-multiplicity walk, visit-product subproblem | Project checker accepted · [PR 226453](https://github.com/lefttosolve2/open-math-agents/pull/226453) |
| [proofs/oeis-a359795.R1.H2.R4.H1.lean](proofs/oeis-a359795.R1.H2.R4.H1.lean) | Subproblem | [PR 221258](https://github.com/lefttosolve2/open-math-agents/pull/221258) |
| [proofs/oeis-a367082.R1.H1.lean](proofs/oeis-a367082.R1.H1.lean) | Subproblem | Local check |
| [proofs/oeis-a367082.R1.H2.lean](proofs/oeis-a367082.R1.H2.lean) | Subproblem | Local check |
| [proofs/oeis-a367082.R1.H4.lean](proofs/oeis-a367082.R1.H4.lean) | Subproblem | Local check |
| [proofs/oeis-a372128.R1.H2.R1.H1.lean](proofs/oeis-a372128.R1.H2.R1.H1.lean) | Subproblem | [PR 220149](https://github.com/lefttosolve2/open-math-agents/pull/220149) |
| [proofs/oeis-a374068.R1.H1.lean](proofs/oeis-a374068.R1.H1.lean) | Matching-product lower bound | Pinned Lean check and project lint. · [PR 226314](https://github.com/lefttosolve2/open-math-agents/pull/226314) |
| [proofs/oeis-a376338.R1.H2.R4.H2.R1.H2.lean](proofs/oeis-a376338.R1.H2.R4.H2.R1.H2.lean) | Subproblem | [PR 225610](https://github.com/lefttosolve2/open-math-agents/pull/225610) |
| [proofs/oeis-a380414.R2.H1.lean](proofs/oeis-a380414.R2.H1.lean) | Subproblem | [PR 224728](https://github.com/lefttosolve2/open-math-agents/pull/224728) |
| [proofs/oeis-a382261.R1.H1.lean](proofs/oeis-a382261.R1.H1.lean) | Subproblem | Local check |
| [proofs/oeis-a382261.R1.H2.R1.H2.lean](proofs/oeis-a382261.R1.H2.R1.H2.lean) | Subproblem | Local check |
| [proofs/oeis-a387231.R1.H1.R1.H1.lean](proofs/oeis-a387231.R1.H1.R1.H1.lean) | Subproblem | [PR 220010](https://github.com/lefttosolve2/open-math-agents/pull/220010) |
| [proofs/oeis-a395970.R3.H1.lean](proofs/oeis-a395970.R3.H1.lean) | Subproblem | [PR 219673](https://github.com/lefttosolve2/open-math-agents/pull/219673) |
| [proofs/oeis-a397323.R1.H1.lean](proofs/oeis-a397323.R1.H1.lean) | Subproblem | [PR 219962](https://github.com/lefttosolve2/open-math-agents/pull/219962) |
| [reductions/PierpontPrime.infinitely_many_pierpont_primes.R2.lean](reductions/PierpontPrime.infinitely_many_pierpont_primes.R2.lean) | Reduction | [PR 220375](https://github.com/lefttosolve2/open-math-agents/pull/220375) |
| [reductions/arxiv-2602.20390.R2.lean](reductions/arxiv-2602.20390.R2.lean) | Reduction | Official checker accepted · [PR 226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |
| [reductions/mo-113783.R2.lean](reductions/mo-113783.R2.lean) | Reduction | [PR 225200](https://github.com/lefttosolve2/open-math-agents/pull/225200) |
| [reductions/mo-220619.R1.lean](reductions/mo-220619.R1.lean) | Reduction | [PR 224856](https://github.com/lefttosolve2/open-math-agents/pull/224856) |
| [reductions/mo-233319.R1.lean](reductions/mo-233319.R1.lean) | Reduction | [PR 219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |
| [reductions/mo-263236.R3.lean](reductions/mo-263236.R3.lean) | Reduction | [PR 225846](https://github.com/lefttosolve2/open-math-agents/pull/225846) |
| [reductions/mo-263236.R4.lean](reductions/mo-263236.R4.lean) | Reduction | [PR 226074](https://github.com/lefttosolve2/open-math-agents/pull/226074) |
| [reductions/mo-266531.R2.lean](reductions/mo-266531.R2.lean) | Reduction | [PR 219692](https://github.com/lefttosolve2/open-math-agents/pull/219692) |
| [reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean](reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean) | Reduction | Local check |
| [reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean](reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean) | Reduction | Local Lean kernel audit |
| [reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.lean](reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.lean) | Reduction | [PR 221553](https://github.com/lefttosolve2/open-math-agents/pull/221553) |
| [reductions/mo-268590.R1.H1.R1.H3.R1.H2.R2.lean](reductions/mo-268590.R1.H1.R1.H3.R1.H2.R2.lean) | Reduction | [PR 224318](https://github.com/lefttosolve2/open-math-agents/pull/224318) |
| [reductions/mo-268590.R2.H2.R2.lean](reductions/mo-268590.R2.H2.R2.lean) | Reduction | [PR 222349](https://github.com/lefttosolve2/open-math-agents/pull/222349) |
| [reductions/mo-292721.R2.lean](reductions/mo-292721.R2.lean) | Reduction | [PR 220612](https://github.com/lefttosolve2/open-math-agents/pull/220612) |
| [reductions/mo-314229.R1.H2.R1.lean](reductions/mo-314229.R1.H2.R1.lean) | Reduction | [PR 224409](https://github.com/lefttosolve2/open-math-agents/pull/224409) |
| [reductions/mo-330240.R3.lean](reductions/mo-330240.R3.lean) | Reduction | [PR 224422](https://github.com/lefttosolve2/open-math-agents/pull/224422) |
| [reductions/mo-336798.R1.lean](reductions/mo-336798.R1.lean) | Reduction | [PR 222850](https://github.com/lefttosolve2/open-math-agents/pull/222850) |
| [reductions/mo-358934.R1.lean](reductions/mo-358934.R1.lean) | Reduction | [PR 225672](https://github.com/lefttosolve2/open-math-agents/pull/225672) |
| [reductions/mo-401753.R2.lean](reductions/mo-401753.R2.lean) | Reduction | [PR 223090](https://github.com/lefttosolve2/open-math-agents/pull/223090) |
| [reductions/mo-428945.R1.lean](reductions/mo-428945.R1.lean) | Reduction | [PR 223502](https://github.com/lefttosolve2/open-math-agents/pull/223502) |
| [reductions/mo-435078.R1.lean](reductions/mo-435078.R1.lean) | Reduction | [PR 221198](https://github.com/lefttosolve2/open-math-agents/pull/221198) |
| [reductions/mo-448407.R1.lean](reductions/mo-448407.R1.lean) | Reduction | [PR 225970](https://github.com/lefttosolve2/open-math-agents/pull/225970) |
| [reductions/mo-455518.R1.lean](reductions/mo-455518.R1.lean) | Reduction | [PR 225366](https://github.com/lefttosolve2/open-math-agents/pull/225366) |
| [reductions/mo-460867.R1.lean](reductions/mo-460867.R1.lean) | Reduction | [PR 224567](https://github.com/lefttosolve2/open-math-agents/pull/224567) |
| [reductions/mo-479342.R2.lean](reductions/mo-479342.R2.lean) | Reduction | [PR 225466](https://github.com/lefttosolve2/open-math-agents/pull/225466) |
| [reductions/mo-480034.R1.lean](reductions/mo-480034.R1.lean) | Reduction | [PR 224704](https://github.com/lefttosolve2/open-math-agents/pull/224704) |
| [reductions/mo-486998.R1.lean](reductions/mo-486998.R1.lean) | Reduction | [PR 222754](https://github.com/lefttosolve2/open-math-agents/pull/222754) |
| [reductions/mo-487945.R1.lean](reductions/mo-487945.R1.lean) | Reduction | [PR 224376](https://github.com/lefttosolve2/open-math-agents/pull/224376) |
| [reductions/mo-507228.R1.H1.R1.lean](reductions/mo-507228.R1.H1.R1.lean) | Reduction | [PR 221809](https://github.com/lefttosolve2/open-math-agents/pull/221809) |
| [reductions/mo-514729.R4.lean](reductions/mo-514729.R4.lean) | Reduction | [PR 225468](https://github.com/lefttosolve2/open-math-agents/pull/225468) |
| [reductions/mo-514938.R1.lean](reductions/mo-514938.R1.lean) | Reduction | [PR 224565](https://github.com/lefttosolve2/open-math-agents/pull/224565) |
| [reductions/mo-516513.R3.lean](reductions/mo-516513.R3.lean) | Reduction | [PR 224169](https://github.com/lefttosolve2/open-math-agents/pull/224169) |
| [reductions/mse-2615963.R3.H2.R1.H1.R1.lean](reductions/mse-2615963.R3.H2.R1.H1.R1.lean) | Reduction | [PR 225510](https://github.com/lefttosolve2/open-math-agents/pull/225510) |
| [reductions/mse-3206134.R3.lean](reductions/mse-3206134.R3.lean) | Reduction | [PR 224262](https://github.com/lefttosolve2/open-math-agents/pull/224262) |
| [reductions/mse-4941096.R3.lean](reductions/mse-4941096.R3.lean) | Reduction | [PR 136515](https://github.com/lefttosolve2/open-math-agents/pull/136515) |
| [reductions/mse-4941096.R5.lean](reductions/mse-4941096.R5.lean) | Reduction | [PR 225804](https://github.com/lefttosolve2/open-math-agents/pull/225804) |
| [reductions/mse-4941096.R6.lean](reductions/mse-4941096.R6.lean) | Reduction | [PR 225861](https://github.com/lefttosolve2/open-math-agents/pull/225861) |
| [reductions/oeis-a008848.R1.H2.R1.H2.R1.lean](reductions/oeis-a008848.R1.H2.R1.H2.R1.lean) | Reduction | [PR 222311](https://github.com/lefttosolve2/open-math-agents/pull/222311) |
| [reductions/oeis-a030127.R1.H2.R1.lean](reductions/oeis-a030127.R1.H2.R1.lean) | Reduction | [PR 223788](https://github.com/lefttosolve2/open-math-agents/pull/223788) |
| [reductions/oeis-a033188.R1.H2.R1.lean](reductions/oeis-a033188.R1.H2.R1.lean) | Reduction | [PR 220068](https://github.com/lefttosolve2/open-math-agents/pull/220068) |
| [reductions/oeis-a037055.R2.lean](reductions/oeis-a037055.R2.lean) | Reduction | [PR 225611](https://github.com/lefttosolve2/open-math-agents/pull/225611) |
| [reductions/oeis-a037059.R2.lean](reductions/oeis-a037059.R2.lean) | Reduction | [PR 220722](https://github.com/lefttosolve2/open-math-agents/pull/220722) |
| [reductions/oeis-a037071.R2.H1.R1.lean](reductions/oeis-a037071.R2.H1.R1.lean) | Reduction | [PR 220903](https://github.com/lefttosolve2/open-math-agents/pull/220903) |
| [reductions/oeis-a051237.R1.lean](reductions/oeis-a051237.R1.lean) | Reduction | [PR 222938](https://github.com/lefttosolve2/open-math-agents/pull/222938) |
| [reductions/oeis-a073761.R1.H2.R2.lean](reductions/oeis-a073761.R1.H2.R2.lean) | Reduction | [PR 223198](https://github.com/lefttosolve2/open-math-agents/pull/223198) |
| [reductions/oeis-a085807.R2.H1.R1.lean](reductions/oeis-a085807.R2.H1.R1.lean) | Reduction | [PR 219832](https://github.com/lefttosolve2/open-math-agents/pull/219832) |
| [reductions/oeis-a087485.R2.lean](reductions/oeis-a087485.R2.lean) | Reduction | [PR 225769](https://github.com/lefttosolve2/open-math-agents/pull/225769) |
| [reductions/oeis-a087599.R1.lean](reductions/oeis-a087599.R1.lean) | Reduction | [PR 224726](https://github.com/lefttosolve2/open-math-agents/pull/224726) |
| [reductions/oeis-a088983.R1.H2.R1.lean](reductions/oeis-a088983.R1.H2.R1.lean) | Reduction | [PR 219671](https://github.com/lefttosolve2/open-math-agents/pull/219671) |
| [reductions/oeis-a095371.R2.lean](reductions/oeis-a095371.R2.lean) | Reduction | [PR 220780](https://github.com/lefttosolve2/open-math-agents/pull/220780) |
| [reductions/oeis-a117223.R1.lean](reductions/oeis-a117223.R1.lean) | Reduction | [PR 221337](https://github.com/lefttosolve2/open-math-agents/pull/221337) |
| [reductions/oeis-a133154.R1.H2.R1.lean](reductions/oeis-a133154.R1.H2.R1.lean) | Reduction | [PR 221329](https://github.com/lefttosolve2/open-math-agents/pull/221329) |
| [reductions/oeis-a133568.R1.H1.R1.lean](reductions/oeis-a133568.R1.H1.R1.lean) | Reduction | [PR 219922](https://github.com/lefttosolve2/open-math-agents/pull/219922) |
| [reductions/oeis-a162180.R2.lean](reductions/oeis-a162180.R2.lean) | Reduction | [PR 224843](https://github.com/lefttosolve2/open-math-agents/pull/224843) |
| [reductions/oeis-a213537.R2.lean](reductions/oeis-a213537.R2.lean) | Reduction | [PR 220973](https://github.com/lefttosolve2/open-math-agents/pull/220973) |
| [reductions/oeis-a216240.R1.lean](reductions/oeis-a216240.R1.lean) | Reduction | [PR 220491](https://github.com/lefttosolve2/open-math-agents/pull/220491) |
| [reductions/oeis-a229130.R1.H1.R1.lean](reductions/oeis-a229130.R1.H1.R1.lean) | Reduction | [PR 221870](https://github.com/lefttosolve2/open-math-agents/pull/221870) |
| [reductions/oeis-a229130.R2.lean](reductions/oeis-a229130.R2.lean) | Reduction | [PR 221939](https://github.com/lefttosolve2/open-math-agents/pull/221939) |
| [reductions/oeis-a230148.R1.H2.R1.lean](reductions/oeis-a230148.R1.H2.R1.lean) | Reduction | [PR 222211](https://github.com/lefttosolve2/open-math-agents/pull/222211) |
| [reductions/oeis-a233386.R1.H2.R1.H1.R1.lean](reductions/oeis-a233386.R1.H2.R1.H1.R1.lean) | Reduction | [PR 222720](https://github.com/lefttosolve2/open-math-agents/pull/222720) |
| [reductions/oeis-a233386.R1.H2.R1.H2.R1.lean](reductions/oeis-a233386.R1.H2.R1.H2.R1.lean) | Reduction | [PR 222784](https://github.com/lefttosolve2/open-math-agents/pull/222784) |
| [reductions/oeis-a236243.R1.lean](reductions/oeis-a236243.R1.lean) | Reduction | [PR 224991](https://github.com/lefttosolve2/open-math-agents/pull/224991) |
| [reductions/oeis-a242133.R1.lean](reductions/oeis-a242133.R1.lean) | Reduction | [PR 224997](https://github.com/lefttosolve2/open-math-agents/pull/224997) |
| [reductions/oeis-a253202.R2.lean](reductions/oeis-a253202.R2.lean) | Reduction | [PR 222757](https://github.com/lefttosolve2/open-math-agents/pull/222757) |
| [reductions/oeis-a257876.R2.lean](reductions/oeis-a257876.R2.lean) | Reduction | [PR 220755](https://github.com/lefttosolve2/open-math-agents/pull/220755) |
| [reductions/oeis-a275344.R1.lean](reductions/oeis-a275344.R1.lean) | Reduction | [PR 225648](https://github.com/lefttosolve2/open-math-agents/pull/225648) |
| [reductions/oeis-a275409.R2.lean](reductions/oeis-a275409.R2.lean) | Reduction | [PR 225272](https://github.com/lefttosolve2/open-math-agents/pull/225272) |
| [reductions/oeis-a279486.R1.lean](reductions/oeis-a279486.R1.lean) | Reduction | [PR 221244](https://github.com/lefttosolve2/open-math-agents/pull/221244) |
| [reductions/oeis-a292570.R1.H2.R1.lean](reductions/oeis-a292570.R1.H2.R1.lean) | Reduction | [PR 219999](https://github.com/lefttosolve2/open-math-agents/pull/219999) |
| [reductions/oeis-a292570.R2.lean](reductions/oeis-a292570.R2.lean) | Reduction | [PR 220215](https://github.com/lefttosolve2/open-math-agents/pull/220215) |
| [reductions/oeis-a293652.R1.H2.R1.lean](reductions/oeis-a293652.R1.H2.R1.lean) | Reduction | Local check |
| [reductions/oeis-a293652.R1.lean](reductions/oeis-a293652.R1.lean) | Reduction | [PR 220711](https://github.com/lefttosolve2/open-math-agents/pull/220711) |
| [reductions/oeis-a297475.R1.H1.R1.lean](reductions/oeis-a297475.R1.H1.R1.lean) | Reduction | [PR 220303](https://github.com/lefttosolve2/open-math-agents/pull/220303) |
| [reductions/oeis-a309791.R2.lean](reductions/oeis-a309791.R2.lean) | Reduction | [PR 221008](https://github.com/lefttosolve2/open-math-agents/pull/221008) |
| [reductions/oeis-a328556.R2.lean](reductions/oeis-a328556.R2.lean) | Reduction | [PR 221151](https://github.com/lefttosolve2/open-math-agents/pull/221151) |
| [reductions/oeis-a328899.R2.lean](reductions/oeis-a328899.R2.lean) | Reduction | [PR 220900](https://github.com/lefttosolve2/open-math-agents/pull/220900) |
| [reductions/oeis-a340462.R2.lean](reductions/oeis-a340462.R2.lean) | Reduction | [PR 223201](https://github.com/lefttosolve2/open-math-agents/pull/223201) |
| [reductions/oeis-a348511.R1.H3.R1.lean](reductions/oeis-a348511.R1.H3.R1.lean) | Reduction | [PR 137439](https://github.com/lefttosolve2/open-math-agents/pull/137439) |
| [reductions/oeis-a350359.R2.lean](reductions/oeis-a350359.R2.lean) | Reduction | [PR 222635](https://github.com/lefttosolve2/open-math-agents/pull/222635) |
| [reductions/oeis-a351538.R2.H1.R1.lean](reductions/oeis-a351538.R2.H1.R1.lean) | Reduction | [PR 220223](https://github.com/lefttosolve2/open-math-agents/pull/220223) |
| [reductions/oeis-a351903.R1.lean](reductions/oeis-a351903.R1.lean) | Reduction | [PR 220280](https://github.com/lefttosolve2/open-math-agents/pull/220280) |
| [reductions/oeis-a353025.R1.lean](reductions/oeis-a353025.R1.lean) | Reduction | [PR 219930](https://github.com/lefttosolve2/open-math-agents/pull/219930) |
| [reductions/oeis-a354073.R1.lean](reductions/oeis-a354073.R1.lean) | Reduction | [PR 225724](https://github.com/lefttosolve2/open-math-agents/pull/225724) |
| [reductions/oeis-a354575.R1.H2.R2.lean](reductions/oeis-a354575.R1.H2.R2.lean) | Reduction | [PR 224340](https://github.com/lefttosolve2/open-math-agents/pull/224340) |
| [reductions/oeis-a355476.R1.H1.R1.lean](reductions/oeis-a355476.R1.H1.R1.lean) | Divisor-multiplicity walk, recurrence reduction | Project checker accepted · [PR 226453](https://github.com/lefttosolve2/open-math-agents/pull/226453) |
| [reductions/oeis-a359795.R1.H2.R4.lean](reductions/oeis-a359795.R1.H2.R4.lean) | Reduction | [PR 221258](https://github.com/lefttosolve2/open-math-agents/pull/221258) |
| [reductions/oeis-a362809.R2.lean](reductions/oeis-a362809.R2.lean) | Reduction | [PR 225148](https://github.com/lefttosolve2/open-math-agents/pull/225148) |
| [reductions/oeis-a363097.R2.lean](reductions/oeis-a363097.R2.lean) | Reduction | [PR 225424](https://github.com/lefttosolve2/open-math-agents/pull/225424) |
| [reductions/oeis-a363381.R1.H2.R1.H2.R1.lean](reductions/oeis-a363381.R1.H2.R1.H2.R1.lean) | Reduction | [PR 223941](https://github.com/lefttosolve2/open-math-agents/pull/223941) |
| [reductions/oeis-a366278.R1.lean](reductions/oeis-a366278.R1.lean) | Reduction | [PR 220417](https://github.com/lefttosolve2/open-math-agents/pull/220417) |
| [reductions/oeis-a372128.R1.H2.R1.lean](reductions/oeis-a372128.R1.H2.R1.lean) | Reduction | [PR 220149](https://github.com/lefttosolve2/open-math-agents/pull/220149) |
| [reductions/oeis-a372975.R1.H2.R1.H1.R1.lean](reductions/oeis-a372975.R1.H2.R1.H1.R1.lean) | Reduction | [PR 219797](https://github.com/lefttosolve2/open-math-agents/pull/219797) |
| [reductions/oeis-a374068.R1.lean](reductions/oeis-a374068.R1.lean) | Reduction to the remaining permutations | Pinned Lean check and project lint. · [PR 226314](https://github.com/lefttosolve2/open-math-agents/pull/226314) |
| [reductions/oeis-a374242.R1.H2.R1.lean](reductions/oeis-a374242.R1.H2.R1.lean) | Reduction | [PR 226071](https://github.com/lefttosolve2/open-math-agents/pull/226071) |
| [reductions/oeis-a375204.R3.lean](reductions/oeis-a375204.R3.lean) | Reduction | [PR 220575](https://github.com/lefttosolve2/open-math-agents/pull/220575) |
| [reductions/oeis-a375567.R1.lean](reductions/oeis-a375567.R1.lean) | Reduction | [PR 219906](https://github.com/lefttosolve2/open-math-agents/pull/219906) |
| [reductions/oeis-a377027.R3.lean](reductions/oeis-a377027.R3.lean) | Reduction | [PR 224628](https://github.com/lefttosolve2/open-math-agents/pull/224628) |
| [reductions/oeis-a380414.R2.lean](reductions/oeis-a380414.R2.lean) | Reduction | [PR 224728](https://github.com/lefttosolve2/open-math-agents/pull/224728) |
| [reductions/oeis-a380483.R1.H2.R1.H2.R1.lean](reductions/oeis-a380483.R1.H2.R1.H2.R1.lean) | Reduction | [PR 220482](https://github.com/lefttosolve2/open-math-agents/pull/220482) |
| [reductions/oeis-a382261.R1.H2.R1.lean](reductions/oeis-a382261.R1.H2.R1.lean) | Reduction | Local check |
| [reductions/oeis-a382261.R1.lean](reductions/oeis-a382261.R1.lean) | Reduction | [PR 222539](https://github.com/lefttosolve2/open-math-agents/pull/222539) |
| [reductions/oeis-a384004.R1.lean](reductions/oeis-a384004.R1.lean) | Reduction | [PR 220465](https://github.com/lefttosolve2/open-math-agents/pull/220465) |
| [reductions/oeis-a387231.R1.H1.R1.lean](reductions/oeis-a387231.R1.H1.R1.lean) | Reduction | [PR 220010](https://github.com/lefttosolve2/open-math-agents/pull/220010) |
| [reductions/oeis-a390795.R1.lean](reductions/oeis-a390795.R1.lean) | Reduction | [PR 224804](https://github.com/lefttosolve2/open-math-agents/pull/224804) |
| [reductions/oeis-a391938.R2.lean](reductions/oeis-a391938.R2.lean) | Reduction | [PR 220560](https://github.com/lefttosolve2/open-math-agents/pull/220560) |
| [reductions/oeis-a394432.R1.H1.R2.lean](reductions/oeis-a394432.R1.H1.R2.lean) | Reduction | [PR 218548](https://github.com/lefttosolve2/open-math-agents/pull/218548) |
| [reductions/oeis-a394957.R1.H2.R2.H2.R1.lean](reductions/oeis-a394957.R1.H2.R2.H2.R1.lean) | Reduction | [PR 219780](https://github.com/lefttosolve2/open-math-agents/pull/219780) |
| [reductions/oeis-a394957.R1.H2.R2.lean](reductions/oeis-a394957.R1.H2.R2.lean) | Reduction | Local check |
| [reductions/oeis-a395970.R3.lean](reductions/oeis-a395970.R3.lean) | Reduction | [PR 219673](https://github.com/lefttosolve2/open-math-agents/pull/219673) |
| [reductions/oeis-a396836.R1.lean](reductions/oeis-a396836.R1.lean) | Reduction | [PR 224449](https://github.com/lefttosolve2/open-math-agents/pull/224449) |
| [reductions/oeis-a397323.R1.lean](reductions/oeis-a397323.R1.lean) | Reduction | [PR 219962](https://github.com/lefttosolve2/open-math-agents/pull/219962) |
| [statements/mo-354948.lean](statements/mo-354948.lean) | Statement correction | [PR 221014](https://github.com/lefttosolve2/open-math-agents/pull/221014) |
| [proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean](proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean) | Subproblem | [PR 226846](https://github.com/lefttosolve2/open-math-agents/pull/226846) · [Checker receipt](receipts/proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean.json) |
| [proofs/arxiv-2303.14266.lean](proofs/arxiv-2303.14266.lean) | Full statement | [Checker receipt](receipts/proofs/arxiv-2303.14266.lean.json) |
| [proofs/arxiv-2309.13663.lean](proofs/arxiv-2309.13663.lean) | Full statement disproof | [PR 231019](https://github.com/lefttosolve2/open-math-agents/pull/231019) · [Checker receipt](receipts/proofs/arxiv-2309.13663.lean.json) |
| [proofs/arxiv-2501.00250.lean](proofs/arxiv-2501.00250.lean) | Full statement | [Checker receipt](receipts/proofs/arxiv-2501.00250.lean.json) |
| [proofs/mo-249489.lean](proofs/mo-249489.lean) | Full statement | [Checker receipt](receipts/proofs/mo-249489.lean.json) |
| [proofs/mo-253990.lean](proofs/mo-253990.lean) | Full statement disproof | [Checker receipt](receipts/proofs/mo-253990.lean.json) |
| [proofs/mo-266783.lean](proofs/mo-266783.lean) | Full statement | [Checker receipt](receipts/proofs/mo-266783.lean.json) |
| [proofs/mo-304012.lean](proofs/mo-304012.lean) | Full statement disproof | [PR 227575](https://github.com/lefttosolve2/open-math-agents/pull/227575) · [Checker receipt](receipts/proofs/mo-304012.lean.json) |
| [proofs/mo-312486.lean](proofs/mo-312486.lean) | Full statement | [Checker receipt](receipts/proofs/mo-312486.lean.json) |
| [proofs/mo-370280.R1.H1.R1.H1.lean](proofs/mo-370280.R1.H1.R1.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/mo-370280.R1.H1.R1.H1.lean.json) |
| [proofs/mo-385762.lean](proofs/mo-385762.lean) | Full statement | [Checker receipt](receipts/proofs/mo-385762.lean.json) |
| [proofs/mo-425858.lean](proofs/mo-425858.lean) | Full statement | [PR 226740](https://github.com/lefttosolve2/open-math-agents/pull/226740) · [Checker receipt](receipts/proofs/mo-425858.lean.json) |
| [proofs/mo-86476.lean](proofs/mo-86476.lean) | Full statement | [PR 227641](https://github.com/lefttosolve2/open-math-agents/pull/227641) · [Checker receipt](receipts/proofs/mo-86476.lean.json) |
| [proofs/mo-86970.lean](proofs/mo-86970.lean) | Full statement disproof | [Checker receipt](receipts/proofs/mo-86970.lean.json) |
| [proofs/oeis-a076361.R1.H2.lean](proofs/oeis-a076361.R1.H2.lean) | Subproblem | [PR 227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) · [Checker receipt](receipts/proofs/oeis-a076361.R1.H2.lean.json) |
| [proofs/oeis-a257843.lean](proofs/oeis-a257843.lean) | Full statement | [Checker receipt](receipts/proofs/oeis-a257843.lean.json) |
| [proofs/oeis-a257862.R2.H1.lean](proofs/oeis-a257862.R2.H1.lean) | Subproblem | [PR 227386](https://github.com/lefttosolve2/open-math-agents/pull/227386) · [Checker receipt](receipts/proofs/oeis-a257862.R2.H1.lean.json) |
| [proofs/oeis-a260947.R1.H1.R1.H2.lean](proofs/oeis-a260947.R1.H1.R1.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R1.H1.R1.H2.lean.json) |
| [proofs/oeis-a260947.R1.H1.R1.H3.lean](proofs/oeis-a260947.R1.H1.R1.H3.lean) | Subproblem | [PR 227719](https://github.com/lefttosolve2/open-math-agents/pull/227719) · [Checker receipt](receipts/proofs/oeis-a260947.R1.H1.R1.H3.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H1.R1.H1.lean](proofs/oeis-a260947.R2.H1.R1.H1.R1.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H1.R1.H1.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H2.lean](proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H2.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H1.R1.H3.lean](proofs/oeis-a260947.R2.H1.R1.H1.R1.H3.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H1.R1.H3.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H2.lean](proofs/oeis-a260947.R2.H1.R1.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H2.lean.json) |
| [proofs/oeis-a260947.R2.H2.lean](proofs/oeis-a260947.R2.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H2.lean.json) |
| [proofs/oeis-a360587.R1.H2.R1.H1.lean](proofs/oeis-a360587.R1.H2.R1.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a360587.R1.H2.R1.H1.lean.json) |
| [proofs/oeis-a360822.R2.H1.lean](proofs/oeis-a360822.R2.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a360822.R2.H1.lean.json) |
| [proofs/oeis-a394555.R3.H2.lean](proofs/oeis-a394555.R3.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a394555.R3.H2.lean.json) |
| [proofs/oeis-a396363.R1.H2.R1.H1.R1.H1.lean](proofs/oeis-a396363.R1.H2.R1.H1.R1.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a396363.R1.H2.R1.H1.R1.H1.lean.json) |
| [proofs/opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2.lean](proofs/opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2.lean) | Subproblem | [PR 226846](https://github.com/lefttosolve2/open-math-agents/pull/226846) · [Checker receipt](receipts/proofs/opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2.lean.json) |
| [reductions/arxiv-2303.02832.R3.lean](reductions/arxiv-2303.02832.R3.lean) | Reduction | [Checker receipt](receipts/reductions/arxiv-2303.02832.R3.lean.json) |
| [reductions/arxiv-2506.03620.R1.lean](reductions/arxiv-2506.03620.R1.lean) | Reduction | [Checker receipt](receipts/reductions/arxiv-2506.03620.R1.lean.json) |
| [reductions/mo-330734.R3.lean](reductions/mo-330734.R3.lean) | Reduction | [Checker receipt](receipts/reductions/mo-330734.R3.lean.json) |
| [reductions/mo-370280.R1.H1.R1.lean](reductions/mo-370280.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/mo-370280.R1.H1.R1.lean.json) |
| [reductions/mo-388795.R2.H1.R1.lean](reductions/mo-388795.R2.H1.R1.lean) | Reduction | [PR 227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) · [Checker receipt](receipts/reductions/mo-388795.R2.H1.R1.lean.json) |
| [reductions/mo-515444.R1.H2.R1.lean](reductions/mo-515444.R1.H2.R1.lean) | Reduction | [Checker receipt](receipts/reductions/mo-515444.R1.H2.R1.lean.json) |
| [reductions/oeis-a029790.R1.H1.R1.H1.R1.lean](reductions/oeis-a029790.R1.H1.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a029790.R1.H1.R1.H1.R1.lean.json) |
| [reductions/oeis-a076361.R1.lean](reductions/oeis-a076361.R1.lean) | Reduction | [PR 227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) · [Checker receipt](receipts/reductions/oeis-a076361.R1.lean.json) |
| [reductions/oeis-a085450.R2.lean](reductions/oeis-a085450.R2.lean) | Reduction | [PR 227546](https://github.com/lefttosolve2/open-math-agents/pull/227546) · [Checker receipt](receipts/reductions/oeis-a085450.R2.lean.json) |
| [reductions/oeis-a257862.R2.lean](reductions/oeis-a257862.R2.lean) | Reduction | [PR 227386](https://github.com/lefttosolve2/open-math-agents/pull/227386) · [Checker receipt](receipts/reductions/oeis-a257862.R2.lean.json) |
| [reductions/oeis-a260947.R1.H1.R1.lean](reductions/oeis-a260947.R1.H1.R1.lean) | Reduction | [PR 227719](https://github.com/lefttosolve2/open-math-agents/pull/227719) · [Checker receipt](receipts/reductions/oeis-a260947.R1.H1.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.H1.R1.lean](reductions/oeis-a260947.R2.H1.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.H1.R1.lean.json) |
| [reductions/oeis-a260947.R2.H1.R1.lean](reductions/oeis-a260947.R2.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.H1.R1.lean.json) |
| [reductions/oeis-a260947.R2.lean](reductions/oeis-a260947.R2.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a260947.R2.lean.json) |
| [reductions/oeis-a316973.R1.lean](reductions/oeis-a316973.R1.lean) | Reduction | [PR 228140](https://github.com/lefttosolve2/open-math-agents/pull/228140) · [Checker receipt](receipts/reductions/oeis-a316973.R1.lean.json) |
| [reductions/oeis-a360587.R1.H2.R1.lean](reductions/oeis-a360587.R1.H2.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a360587.R1.H2.R1.lean.json) |
| [reductions/oeis-a360822.R2.lean](reductions/oeis-a360822.R2.lean) | Reduction | [PR 226682](https://github.com/lefttosolve2/open-math-agents/pull/226682) · [Checker receipt](receipts/reductions/oeis-a360822.R2.lean.json) |
| [reductions/oeis-a394555.R3.lean](reductions/oeis-a394555.R3.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a394555.R3.lean.json) |
| [reductions/oeis-a396363.R1.H2.R1.H1.R1.lean](reductions/oeis-a396363.R1.H2.R1.H1.R1.lean) | Reduction | [Checker receipt](receipts/reductions/oeis-a396363.R1.H2.R1.H1.R1.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean](proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean.json) |
| [reductions/oeis-a325808.R1.lean](reductions/oeis-a325808.R1.lean) | Reduction | [PR 228504](https://github.com/lefttosolve2/open-math-agents/pull/228504) · [Checker receipt](receipts/reductions/oeis-a325808.R1.lean.json) |
| [proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean](proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean) | Subproblem | [Checker receipt](receipts/proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean.json) |
| [proofs/arxiv-2209.09843.R3.H1.lean](proofs/arxiv-2209.09843.R3.H1.lean) | Subproblem | [PR 229067](https://github.com/lefttosolve2/open-math-agents/pull/229067) · [Checker receipt](receipts/proofs/arxiv-2209.09843.R3.H1.lean.json) |
| [proofs/mo-250801.R2.H2.R1.H2.lean](proofs/mo-250801.R2.H2.R1.H2.lean) | Subproblem | [PR 230813](https://github.com/lefttosolve2/open-math-agents/pull/230813) · [Checker receipt](receipts/proofs/mo-250801.R2.H2.R1.H2.lean.json) |
| [proofs/oeis-a069748.R1.H1.R1.H2.lean](proofs/oeis-a069748.R1.H1.R1.H2.lean) | Subproblem | [PR 230960](https://github.com/lefttosolve2/open-math-agents/pull/230960) · [Checker receipt](receipts/proofs/oeis-a069748.R1.H1.R1.H2.lean.json) |
| [proofs/oeis-a079104.R2.H1.lean](proofs/oeis-a079104.R2.H1.lean) | Subproblem | [PR 229773](https://github.com/lefttosolve2/open-math-agents/pull/229773) · [Checker receipt](receipts/proofs/oeis-a079104.R2.H1.lean.json) |
| [proofs/oeis-a133144.R2.H1.lean](proofs/oeis-a133144.R2.H1.lean) | Subproblem | [PR 229354](https://github.com/lefttosolve2/open-math-agents/pull/229354) · [Checker receipt](receipts/proofs/oeis-a133144.R2.H1.lean.json) |
| [proofs/oeis-a175402.R2.H2.lean](proofs/oeis-a175402.R2.H2.lean) | Subproblem | [PR 230720](https://github.com/lefttosolve2/open-math-agents/pull/230720) · [Checker receipt](receipts/proofs/oeis-a175402.R2.H2.lean.json) |
| [proofs/oeis-a277338.R1.H1.lean](proofs/oeis-a277338.R1.H1.lean) | Subproblem | [PR 230480](https://github.com/lefttosolve2/open-math-agents/pull/230480) · [Checker receipt](receipts/proofs/oeis-a277338.R1.H1.lean.json) |
| [proofs/oeis-a278937.R2.H2.lean](proofs/oeis-a278937.R2.H2.lean) | Subproblem | [PR 231089](https://github.com/lefttosolve2/open-math-agents/pull/231089) · [Checker receipt](receipts/proofs/oeis-a278937.R2.H2.lean.json) |
| [proofs/oeis-a278937.R3.H2.lean](proofs/oeis-a278937.R3.H2.lean) | Subproblem | [PR 231305](https://github.com/lefttosolve2/open-math-agents/pull/231305) · [Checker receipt](receipts/proofs/oeis-a278937.R3.H2.lean.json) |
| [proofs/oeis-a300012.R1.H1.lean](proofs/oeis-a300012.R1.H1.lean) | Subproblem | [PR 229977](https://github.com/lefttosolve2/open-math-agents/pull/229977) · [Checker receipt](receipts/proofs/oeis-a300012.R1.H1.lean.json) |
| [proofs/oeis-a328549.lean](proofs/oeis-a328549.lean) | Full statement disproof | [PR 228690](https://github.com/lefttosolve2/open-math-agents/pull/228690) · [Checker receipt](receipts/proofs/oeis-a328549.lean.json) |
| [proofs/oeis-a358535.R1.H1.lean](proofs/oeis-a358535.R1.H1.lean) | Subproblem | [PR 230604](https://github.com/lefttosolve2/open-math-agents/pull/230604) · [Checker receipt](receipts/proofs/oeis-a358535.R1.H1.lean.json) |
| [proofs/oeis-a397826.R2.H2.lean](proofs/oeis-a397826.R2.H2.lean) | Subproblem | [PR 230564](https://github.com/lefttosolve2/open-math-agents/pull/230564) · [Checker receipt](receipts/proofs/oeis-a397826.R2.H2.lean.json) |
| [reductions/arxiv-2209.09843.R3.lean](reductions/arxiv-2209.09843.R3.lean) | Reduction | [PR 229067](https://github.com/lefttosolve2/open-math-agents/pull/229067) · [Checker receipt](receipts/reductions/arxiv-2209.09843.R3.lean.json) |
| [reductions/mo-152889.R3.lean](reductions/mo-152889.R3.lean) | Reduction | [PR 230894](https://github.com/lefttosolve2/open-math-agents/pull/230894) · [Checker receipt](receipts/reductions/mo-152889.R3.lean.json) |
| [reductions/mo-250801.R2.H2.R1.lean](reductions/mo-250801.R2.H2.R1.lean) | Reduction | [PR 230813](https://github.com/lefttosolve2/open-math-agents/pull/230813) · [Checker receipt](receipts/reductions/mo-250801.R2.H2.R1.lean.json) |
| [reductions/mo-323194.R2.lean](reductions/mo-323194.R2.lean) | Reduction | [PR 228903](https://github.com/lefttosolve2/open-math-agents/pull/228903) · [Checker receipt](receipts/reductions/mo-323194.R2.lean.json) |
| [reductions/mo-369515.R2.lean](reductions/mo-369515.R2.lean) | Reduction | [PR 229349](https://github.com/lefttosolve2/open-math-agents/pull/229349) · [Checker receipt](receipts/reductions/mo-369515.R2.lean.json) |
| [reductions/oeis-a023189.R1.H3.R1.lean](reductions/oeis-a023189.R1.H3.R1.lean) | Reduction | [PR 230175](https://github.com/lefttosolve2/open-math-agents/pull/230175) · [Checker receipt](receipts/reductions/oeis-a023189.R1.H3.R1.lean.json) |
| [reductions/oeis-a023189.R2.lean](reductions/oeis-a023189.R2.lean) | Reduction | [PR 230162](https://github.com/lefttosolve2/open-math-agents/pull/230162) · [Checker receipt](receipts/reductions/oeis-a023189.R2.lean.json) |
| [reductions/oeis-a069748.R1.H1.R1.lean](reductions/oeis-a069748.R1.H1.R1.lean) | Reduction | [PR 230960](https://github.com/lefttosolve2/open-math-agents/pull/230960) · [Checker receipt](receipts/reductions/oeis-a069748.R1.H1.R1.lean.json) |
| [reductions/oeis-a079104.R2.lean](reductions/oeis-a079104.R2.lean) | Reduction | [PR 229773](https://github.com/lefttosolve2/open-math-agents/pull/229773) · [Checker receipt](receipts/reductions/oeis-a079104.R2.lean.json) |
| [reductions/oeis-a084827.R1.H2.R1.lean](reductions/oeis-a084827.R1.H2.R1.lean) | Reduction | [PR 230690](https://github.com/lefttosolve2/open-math-agents/pull/230690) · [Checker receipt](receipts/reductions/oeis-a084827.R1.H2.R1.lean.json) |
| [reductions/oeis-a085910.R1.lean](reductions/oeis-a085910.R1.lean) | Reduction | [PR 230763](https://github.com/lefttosolve2/open-math-agents/pull/230763) · [Checker receipt](receipts/reductions/oeis-a085910.R1.lean.json) |
| [reductions/oeis-a133144.R2.lean](reductions/oeis-a133144.R2.lean) | Reduction | [PR 229354](https://github.com/lefttosolve2/open-math-agents/pull/229354) · [Checker receipt](receipts/reductions/oeis-a133144.R2.lean.json) |
| [reductions/oeis-a135470.R1.H1.R1.lean](reductions/oeis-a135470.R1.H1.R1.lean) | Reduction | [PR 229624](https://github.com/lefttosolve2/open-math-agents/pull/229624) · [Checker receipt](receipts/reductions/oeis-a135470.R1.H1.R1.lean.json) |
| [reductions/oeis-a135470.R2.lean](reductions/oeis-a135470.R2.lean) | Reduction | [PR 229599](https://github.com/lefttosolve2/open-math-agents/pull/229599) · [Checker receipt](receipts/reductions/oeis-a135470.R2.lean.json) |
| [reductions/oeis-a136958.R2.lean](reductions/oeis-a136958.R2.lean) | Reduction | [PR 228504](https://github.com/lefttosolve2/open-math-agents/pull/228504) · [Checker receipt](receipts/reductions/oeis-a136958.R2.lean.json) |
| [reductions/oeis-a175402.R2.lean](reductions/oeis-a175402.R2.lean) | Reduction | [PR 230720](https://github.com/lefttosolve2/open-math-agents/pull/230720) · [Checker receipt](receipts/reductions/oeis-a175402.R2.lean.json) |
| [reductions/oeis-a202940.R1.H2.R2.lean](reductions/oeis-a202940.R1.H2.R2.lean) | Reduction | [PR 228807](https://github.com/lefttosolve2/open-math-agents/pull/228807) · [Checker receipt](receipts/reductions/oeis-a202940.R1.H2.R2.lean.json) |
| [reductions/oeis-a210380.R1.lean](reductions/oeis-a210380.R1.lean) | Reduction | [PR 229855](https://github.com/lefttosolve2/open-math-agents/pull/229855) · [Checker receipt](receipts/reductions/oeis-a210380.R1.lean.json) |
| [reductions/oeis-a260929.R1.H3.R1.lean](reductions/oeis-a260929.R1.H3.R1.lean) | Reduction | [PR 230005](https://github.com/lefttosolve2/open-math-agents/pull/230005) · [Checker receipt](receipts/reductions/oeis-a260929.R1.H3.R1.lean.json) |
| [reductions/oeis-a260946.R2.lean](reductions/oeis-a260946.R2.lean) | Reduction | [PR 229337](https://github.com/lefttosolve2/open-math-agents/pull/229337) · [Checker receipt](receipts/reductions/oeis-a260946.R2.lean.json) |
| [reductions/oeis-a266363.R1.H1.R1.lean](reductions/oeis-a266363.R1.H1.R1.lean) | Reduction | [PR 229148](https://github.com/lefttosolve2/open-math-agents/pull/229148) · [Checker receipt](receipts/reductions/oeis-a266363.R1.H1.R1.lean.json) |
| [reductions/oeis-a266363.R1.H2.R1.lean](reductions/oeis-a266363.R1.H2.R1.lean) | Reduction | [PR 229674](https://github.com/lefttosolve2/open-math-agents/pull/229674) · [Checker receipt](receipts/reductions/oeis-a266363.R1.H2.R1.lean.json) |
| [reductions/oeis-a277338.R1.lean](reductions/oeis-a277338.R1.lean) | Reduction | [PR 230480](https://github.com/lefttosolve2/open-math-agents/pull/230480) · [Checker receipt](receipts/reductions/oeis-a277338.R1.lean.json) |
| [reductions/oeis-a278937.R2.lean](reductions/oeis-a278937.R2.lean) | Reduction | [PR 231089](https://github.com/lefttosolve2/open-math-agents/pull/231089) · [Checker receipt](receipts/reductions/oeis-a278937.R2.lean.json) |
| [reductions/oeis-a278937.R3.lean](reductions/oeis-a278937.R3.lean) | Reduction | [PR 231305](https://github.com/lefttosolve2/open-math-agents/pull/231305) · [Checker receipt](receipts/reductions/oeis-a278937.R3.lean.json) |
| [reductions/oeis-a325638.R2.lean](reductions/oeis-a325638.R2.lean) | Reduction | [PR 229475](https://github.com/lefttosolve2/open-math-agents/pull/229475) · [Checker receipt](receipts/reductions/oeis-a325638.R2.lean.json) |
| [reductions/oeis-a326923.R2.lean](reductions/oeis-a326923.R2.lean) | Reduction | [PR 229392](https://github.com/lefttosolve2/open-math-agents/pull/229392) · [Checker receipt](receipts/reductions/oeis-a326923.R2.lean.json) |
| [reductions/oeis-a343411.R1.H2.R1.H1.R1.H1.R1.lean](reductions/oeis-a343411.R1.H2.R1.H1.R1.H1.R1.lean) | Reduction | [PR 230469](https://github.com/lefttosolve2/open-math-agents/pull/230469) · [Checker receipt](receipts/reductions/oeis-a343411.R1.H2.R1.H1.R1.H1.R1.lean.json) |
| [reductions/oeis-a352801.R1.H2.R2.lean](reductions/oeis-a352801.R1.H2.R2.lean) | Reduction | [PR 229785](https://github.com/lefttosolve2/open-math-agents/pull/229785) · [Checker receipt](receipts/reductions/oeis-a352801.R1.H2.R2.lean.json) |
| [reductions/oeis-a356379.R2.lean](reductions/oeis-a356379.R2.lean) | Reduction | [PR 230191](https://github.com/lefttosolve2/open-math-agents/pull/230191) · [Checker receipt](receipts/reductions/oeis-a356379.R2.lean.json) |
| [reductions/oeis-a358535.R1.lean](reductions/oeis-a358535.R1.lean) | Reduction | [PR 230604](https://github.com/lefttosolve2/open-math-agents/pull/230604) · [Checker receipt](receipts/reductions/oeis-a358535.R1.lean.json) |
| [reductions/oeis-a376338.R1.H2.R4.H1.R1.H2.R1.lean](reductions/oeis-a376338.R1.H2.R4.H1.R1.H2.R1.lean) | Reduction | [PR 230312](https://github.com/lefttosolve2/open-math-agents/pull/230312) · [Checker receipt](receipts/reductions/oeis-a376338.R1.H2.R4.H1.R1.H2.R1.lean.json) |
| [reductions/oeis-a397826.R2.lean](reductions/oeis-a397826.R2.lean) | Reduction | [PR 230564](https://github.com/lefttosolve2/open-math-agents/pull/230564) · [Checker receipt](receipts/reductions/oeis-a397826.R2.lean.json) |
| [reductions/oeis-a398604.R1.H2.R1.lean](reductions/oeis-a398604.R1.H2.R1.lean) | Reduction | [PR 229041](https://github.com/lefttosolve2/open-math-agents/pull/229041) · [Checker receipt](receipts/reductions/oeis-a398604.R1.H2.R1.lean.json) |
| [reductions/oeis-a399797.R1.H1.R2.lean](reductions/oeis-a399797.R1.H1.R2.lean) | Reduction | [PR 228595](https://github.com/lefttosolve2/open-math-agents/pull/228595) · [Checker receipt](receipts/reductions/oeis-a399797.R1.H1.R2.lean.json) |
