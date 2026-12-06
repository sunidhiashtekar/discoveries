# Circuit and proof evidence

This collection records Sunidhi Ashtekar’s public submissions to [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs) and a separate set of local Lean findings.

## Public submissions

The 75 non-draft author submissions include 37 GitHub merges and 38 closures without a merge. Among the latter, the upstream checker or desk accepted 31, declined to build six, and retired one unit before a check. Each entry in the submission register links to the pull request, available checker comments, and its immutable source. Sources for merges match their upstream merge commit. Sources for closed submissions match the author’s head commit. Branch names alone are insufficient to reproduce these records.

The source snapshots under `upstream/` come from the project and author's submission fork. The upstream project uses the Apache License 2.0, reproduced in [upstream/LICENSE](upstream/LICENSE). Retain that license and source notices when redistributing upstream code. Where local work adapts a circuit, lemma, or certificate, its module and README preserve the available donor attribution and sources. The staged bundles provide evidence for the claims described in the register. The archive does not confer authorship of the upstream library, incorporated third-party certificates, or other authors’ parallel submissions.

## Local findings

[The local artifact index](../../solves/circuits/artifact-index.json) lists the files, byte lengths, SHA-256 digests and theorem names in each bundle. Local proofs, local project-checker receipts and independent reproductions are identified separately from public submissions. Some bundles share dependencies or revisit an earlier bound. A bundle or module count is not a count of distinct theorems. The independent replay for L-meta-79856 cites Dekelsb’s original proof. The copied-row theorem records the specific existing Sarvesh Kapre sources used for its positive-circuit half. Source attribution in other local READMEs and Lean modules applies to those files.

[Fresh verification](../../solves/circuits/verification.json) records complete kernel runs for the Petersen and two-inversion collections, exhaustive truth-table checks of the 658 saved small-core witnesses across two banks, and one new end-to-end Lean replay from each bank. The two banks can contain overlapping tables. Other claims are tied to archived Lean evidence, original attribution, and locally recorded validation. An upper bound, a conditional result, and an exhaustive native search are described at those respective strengths.

## Reproduction

Use the upstream project's pinned Lean toolchain. The fresh replays used Lean 4.36.0 and a local project environment based on [this commit](https://github.com/open-goat/pequalnp-proofs/tree/00e021a77f81dbd8c0865399b97751aaadfd722b/lean), with required dependencies built. For a public PR, check out the exact source commit and repository from its record. In the project's `lean` directory, resolve the pinned Lake dependencies, fetch the Mathlib cache with `lake exe cache get`, and build `lake build PEqualNP.Defs`. Build the appropriate module target with `lake build +PEqualNP.Outside.MODULE`, substituting its source stem. Include any additional imported library targets in the local environment. For a local bundle, extract it into a separate directory, consult its README and follow its module order. Individual proof source files, local validator receipts and the upstream merge record are different evidence.

The [archive manifest](../../data/artifacts.sha256) gives the digest for each checked-in evidence file, including the searchable local index.
