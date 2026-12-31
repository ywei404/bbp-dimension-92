# Verification records

## Current proof sources

The [Windows build](windows-evaluations/README.md) used Lean 4.37.1 with four threads. It compiled 282 modules and checked 3,007 axiom reports. Four targeted kernel replays covered 117 modules and recovered the 113 supplementary theorems. The external assumptions in [Sections 22 and 23](../lean/project/ASSUMPTIONS.md) remain explicit.

The [module receipts](windows-evaluations/modules.json) and [archive](windows-evaluations/Windows-Evaluations.zip) identify the exact sources, compiled objects and outputs of that run. Its original summary records the distribution manifests in effect when it ran. The present packaging changes the reference logs, checks and documentation. The offline verifier compares each of the 282 Lean sources and four replay programs with the recorded source hashes, and checks every log in the archive. The 272 baseline module logs and three baseline replay reports in the Lean project match that archive byte for byte.

The [Linux build](linux-evaluations/README.md) passed on 31 December 2026 with the same Lean source files and replay programs. Its [transcript](linux-evaluations/build.log) records 21 computational checks, 282 modules, 3,007 axiom reports and four kernel replays. The [summary](linux-evaluations/summary.json) records exit code 0. Run `python3 -B evidence/linux-evaluations/verify.py` to compare the archived results.

## Historical baseline

The [run order](run.json), [receipts](receipts.json), [compilation summary](compiled.json), [table counts](tables.json) and [offline log](offline.log) describe the earlier 272-module build. Its original platform archives are retained outside this distribution. Historical JSON digests are checked against the [earlier inventory](../lean/project/audit/edition.json). They are distinct from the current Windows receipts.

Run `python3 -B reproduce.py --records` from the repository root for an offline check. A fresh build uses `python3 -B reproduce.py --full --threads 4` or the one-click launcher.
