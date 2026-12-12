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

A subsequent run accepted 17 more source files, including the analytic-spread quotient and two-regular graph theorems. The [checker results](diagnostic-replays/december-7-follow-up.json) give the target and imports for each file.

### LCM interval follow-up

The official checker accepted both MO 507228 files on a dedicated copy of the pinned checkout with the matching parent modules already built. The replay used the archived inputs and original proof bytes. [Reduction receipt](follow-up-receipts/reductions/mo-507228.R1.H1.R1.lean.json) · [Subproof receipt](follow-up-receipts/proofs/mo-507228.R1.H1.R1.H1.lean.json)

If a cold run reaches the checker’s 20-minute import-build limit, the pinned checkout retains the staged source. From the archive directory, prebuild the module named by that diagnostic in the same checkout, then rerun the original command. For the reduction the module is `OMAReductions.R_mo_507228_R1`. For the subproof it is `OMAReductions.R_mo_507228_R1_H1_R1`.

```sh
(cd fc && lake build OMAReductions.R_mo_507228_R1)
python3 replay.py reductions/mo-507228.R1.H1.R1.lean --checker checker --fc fc
```

On December 8 the independent replay of [the odd-deficiency-six subproblem](proofs/oeis-a087485.R2.H1.lean) passed after its parent statement was built. The 54 overnight additions have individual checker receipts next to their index entries. Those receipts record the original checks.

## December 11 archive update

The 48 additional files were matched byte for byte to their public pull-request revisions. Each entry includes its original checker receipt and pinned local inputs. The update verifies the Git blob IDs and dependencies. It does not represent a fresh independent Lean run for each file. Two previously archived files now also link to their submitted revisions.
