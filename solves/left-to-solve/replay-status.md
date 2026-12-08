# Independent checker replay

The December 7 batch attempted 113 archived entries. The checker accepted 107. The table records the six other outcomes of that run. Later additions await fresh replay. Each recorded receipt applies to the file named in it.

| Archived file | Outcome in this run |
| --- | --- |
| [proofs/mo-106746.R1.H1.lean](proofs/mo-106746.R1.H1.lean) | The local source includes a trailing axiom report excluded by submission lint. |
| [proofs/mo-106746.R1.H2.lean](proofs/mo-106746.R1.H2.lean) | The local source includes a trailing axiom report excluded by submission lint. |
| [proofs/mo-360496.lean](proofs/mo-360496.lean) | timeout: over 30 minutes |
| [proofs/mo-507228.R1.H1.R1.H1.lean](proofs/mo-507228.R1.H1.R1.H1.lean) | could not build imported module OMAReductions.R_mo_507228_R1_H1_R1 |
| [proofs/oeis-a323830.lean](proofs/oeis-a323830.lean) | timeout: over 30 minutes |
| [reductions/mo-507228.R1.H1.R1.lean](reductions/mo-507228.R1.H1.R1.lean) | could not build imported module OMAReductions.R_mo_507228_R1 |

### Johnson genus follow-up

The checker accepted both proofs after removing their final `#print axioms OMA.solution` command. That command prints an audit report after the theorem has been defined. Every theorem and proof term is identical in the two versions. The original files are preserved above. The follow-up records pin both byte sequences.

```sh
python3 replay.py proofs/mo-106746.R1.H1.lean --checker checker --fc fc --omit-axiom-report
python3 replay.py proofs/mo-106746.R1.H2.lean --checker checker --fc fc --omit-axiom-report
```

[Genus-two proof receipt](diagnostic-replays/proofs/mo-106746.R1.H1.lean.json) · [Dart-count and Euler-bound receipt](diagnostic-replays/proofs/mo-106746.R1.H2.lean.json).

The next batch independently accepted the [deterministic-shift proof](receipts/proofs/mo-163171.lean.json), the [Steenrod symmetry proof](receipts/proofs/mo-180636.lean.json), and the [fake Laver table bound](receipts/proofs/mo-221344.lean.json). Each used the archived statement and three standard axioms.

The [sparse Laver family proof](receipts/proofs/mo-221409.lean.json) also passed the independent replay.

The [E₈ parity proof](receipts/proofs/mo-272816.lean.json) passed the independent replay.

The [MO 448407 proof](proofs/mo-448407.lean) passed the [independent checker replay](diagnostic-replays/proofs/mo-448407.lean.json).

A subsequent run accepted 13 more source files, including the analytic-spread quotient and two-regular graph theorems. The [checker results](diagnostic-replays/december-7-follow-up.json) give the target and imports for each file.
