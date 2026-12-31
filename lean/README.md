# BBP v13r3 · compact source edition

The current namespace is `BBP.Evaluations`. The reference transcripts are the outputs of the four-thread Windows build. The historical measurements below describe the original v13r3 sources. The two sets of digests are checked separately.

## Build and check

From the extracted directory, use Python 3.10 or newer. The generator uses only the standard library and requires no network connection.

```sh
python -B compact.py
```

This creates a standard Lean project in `build` after regenerating the certificates, comparing all expanded file digests and running the offline audit. An existing output is checked without overwriting it. Use `python -B compact.py --check` to test a fresh regeneration in temporary storage or `python -B compact.py --out another-directory` for a new working tree. For Lean editing, open the expanded project. Keep edits separate from the archived evidence. A digest mismatch after editing is expected.

The offline audit checks evidence supplied with the release. To compile the entire proof in Lean again, run the following from the expanded directory with Elan and Git installed. This can take several hours.

```sh
cd build
lake exe cache get
lake env python -B verify.py --replay --threads 4
```

Start with `build/I180All.lean`, the [coverage guide](project/manuscript/COVERAGE.md) and the [assumptions](project/ASSUMPTIONS.md). The numerical classification that requires a period hypothesis still has that hypothesis. The compiler and Mathlib versions are pinned to 4.37.1.

## What changed

| Measure | v13r2 | v13r3 |
| --- | ---: | ---: |
| Lean source and template lines, including the three audit programs | 166,450 | 110,106 |
| Additional Python lines for regeneration and assembly | 0 | 491 |
| Lean lines after generation, including the audit programs | 166,450 | 166,334 |
| Proof modules reachable from the entry point | 272 | 272 |
| Printed axiom checks, including repeated queries | 2,894 | 2,894 |

The counts include comments and blank lines. The same four original Python utilities are present in both releases. The compact source saves 55,853 lines even after counting the new generator. The two handwritten changes account for 116 lines of the reduction in the expanded files. The rest comes from regenerating numeric witnesses and repeated Lean commands. The resulting Lean workload stays close to the original.

* `project/PlaneFinish.lean` shares one field of algebraic weights across five uses. The proofs of rational and target membership are reused.
* `project/OrderPositive.lean` uses indices 69 + a and 79 + a with the residue 2a modulo p. Lean still checks every admissible case.
* `SharpBasis/` splits the former 64,730-line file into 22 ordered source fragments. In particular, 01 contains the interval ranks, 03 the licensed Baker proof, 17 the dimension lower bound, 19 the orbit supports and 20 the modular rank checker. The fragments are concatenated before elaboration. [Attribution and license](project/THIRD_PARTY.md) are retained.
* `minors.py` derives the grid data from the Lean support lists, reconstructs the slot recurrence, selects pivots and computes the inverse and quotient witnesses. It builds 292 initial and 233 additional minors. At height 1429 both the original 48-row minor and the enlarged 52-row minor are retained.
* `render.py` regenerates the 99 minor batches and 205 projection batches. The 30 large projections share the Lean template `RowChecks.lean.in`. The carry and row ranges are generated in `rows.py`. The historical generator names in expanded comments are retained for exact reproduction.

## Historical verification of the original v13r3 compact edition

All 12 regenerated modules reproduce the v13r2 source bytes exactly. Of the 275 expanded Lean files, 273 are identical to the parent. The two edited modules and their entire downstream closure (five modules in all) were compiled twice using separate output directories and four threads. Both runs gave identical object and log digests. Three large certificate modules were also recompiled. The two supplementary kernel audits covered 55 and 15 modules. Unchanged dependencies were checked against the earlier object digests. That incremental check did not repeat a clean build of all 272 modules. The later clean runs are recorded separately in the repository evidence.

See [the incremental compilation record](project/audit/compact.json) and [the expanded project guide](project/README.md). The compact manifest protects the distributed inputs against accidental changes. The separate expanded manifest and verifier check the generated project. The generator contributes no new Lean axioms.
