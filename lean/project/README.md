# Lean verification of the BBP multiplier classification

Compact edition v13r3 of manuscript v13, expanded proof tree

The proof files use the namespace `BBP.Evaluations`. The 272 reference transcripts and three kernel outputs were taken from the clean Windows build. The original JSON receipts are historical records. Their source and log hashes are checked against the original manifest reconstructed from `audit/edition.json`. The current manifest binds the files used here.

## Results and scope

The combined entry point is `I180All.lean`. It imports `BBPFinal.lean` and the independent interval proof in `I180Final.lean`. The logs of both entry points in `records` print the main statements and their axiom lists. The [coverage guide](manuscript/COVERAGE.md) maps the statements to the paper. Read [the external inputs](ASSUMPTIONS.md) with the last three theorem statements in `BBPFinal.lean`. In particular the unrestricted numerical classification in degree two uses a period hypothesis. No theorem in this distribution asserts the validity of a cited preprint.

The 92 principal rows and the 12 starred rows give 104 exact degree-one evaluations. The multiplier span has dimension 92. Its four local dimensions are 80, 9, 5 and 1. The corresponding formal series span has dimension 94 and a two-dimensional evaluation kernel. The ten degree-two evaluations hold without the period hypothesis. The classification with the two explicit tests and the classification of all numerical identities have different hypotheses.

The section on forced factors now contains the general divisibility theorem, the projection of an actual sum, the ten factor checks, and the three candidate spaces of dimensions 14, 10 and 8. For each odd prime p and each integer exponent a with 1 ≤ a < p, the formal statement `BBP.Prime13.prime_orders` combines the 34 positive cases with the general exclusion. 

The cubic certificate uses the signed classes of the manuscript. For each cubic embedding, both signs of the quadratic generator and all 34 rows use one logarithmic splitting. The finite computation compares all integer coefficients after normalization, retaining the factor of two on classes that may have order two. The logarithmic corrections cancel and yield the lattice constraint. The three exact orbit values can also be recovered from an independent analytic proof and the multiplication law. The 180-term argument of Section 18.3 is now a second proof of the exact values. The two analytic tails, all six rational coordinates, both arctangent bounds and the enclosure inequalities are verified in Lean. The dependency audit checks that this argument does not use the earlier evaluation. See the [proof map](manuscript/COVERAGE.md) and `audit/kernel-180.txt`.

## Contents

* `manuscript/BBP_Dimension_92.tex` is the revised English manuscript source. The original source is left intact in the research workspace. No newly typeset PDF is included.
* `BBP_Public_v13.zip` is the unchanged earlier computational supplement with its original code and tables. Its commit and digest in Section 24 apply to that release only.
* `modules.json` gives the order of the project modules. `records` pairs current log files with historical JSON receipts. The current receipts are in the repository under `evidence/windows-evaluations/`. The independent kernel reports and the computational transcript appear in `audit`.
* `SHA256.json` covers the distributed files apart from the manifest itself. A checksum establishes integrity relative to the manifest. It does not authenticate the author.
* The formalization of Baker's theorem is included in the earlier sources. See `THIRD_PARTY.md` and `LICENSE-Baker.txt`. The auxiliary audit executables in `audit` are never imported by proofs.

## Reproduction

Extract the package at a short path. The offline checks use Python 3.10 or later and only its standard library. Run these commands from the extracted root.

```sh
python -B verify.py
python -B LogGridReproduce.py
```

The first command also runs `check_interval180.py` to recompute the rational coordinates and inequalities. It checks the archive inventory, SHA-256 digests, source and log receipts, dependency order and all printed axiom lists. It verifies that the joint entry point reaches every proof module. It checks the recorded completion messages for the 21 original computational checks and the 12 independent grid enclosures. The second command recomputes the grid enclosures. The first command also compares the two Lean coefficient exports with both catalogues and checks the 34 rows against the table in the manuscript. Repeated axiom reports check central declarations at more than one stage. The allowed logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. A hypothesis supplied as a parameter remains in force even when these are the only logical dependencies.

For an independent proof check install Elan and Git. The pinned toolchain is Lean 4.37.1. Lake resolves the Mathlib revision in the supplied manifest. A complete run creates fresh project objects in a temporary directory, processing one source at a time. The large exact rank calculations may take several hours.

```sh
lake exe cache get
lake env python -B verify.py --replay --threads 4
```

For the original computational checks extract `BBP_Public_v13.zip` separately. Copy the revised TeX file next to its `verify.py` and run `python -B verify.py` there with Node.js available. This runs the original checks without a PDF. Use the original edition if exercising the historical PDF comparison commands.

## Historical verification record for v13r3

The import closure still contains 272 modules and 2,894 printed axiom reports, including repeated checks. Sections 22 and 23 retain their hypotheses. The last 15 modules and their 52 reports cover the separate 180-term argument.

In the original v13r3 comparison with v13r2, only two expanded Lean files changed. The plane classification uses one field of algebraic numbers and shared rational and target membership lemmas. The positive prime-order witnesses for 11 and 13 use the row index and residue formulas followed by finite case splitting. All other expanded Lean sources, including the audit utilities, reproduce the parent bytes.

The two modified modules and the three modules downstream were compiled twice with Lean 4.37.1 and four threads. The two runs used separate output directories and existing, hash-checked objects for unaffected prerequisites. Every object and transcript agreed between runs. The 55-module and 15-module kernel audits were rerun. Consolidating private declarations changed the first count from 2,615 to 2,607. The interval audit still covers 190 entries. The per-module build ledgers combine the earlier checks of unchanged files with the checks of the new revision. See 'audit/compact.json' for the exact scope and the three additional certificate compilations. The expensive projection proofs were regenerated byte for byte, with their original compilation records retained.

The manuscript and the original v13 computational archive are unchanged. The verifier now checks the archived and current digests separately. An independent complete replay is available with the Lake command above.
