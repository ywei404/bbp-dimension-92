# Windows verification of the renamed evaluation lemmas

**PASS** · Lean 4.37.1 · 4 threads · 4 h 17 min 40 s

The verified proof revision `5d156a6098a48834989b99550a4236c1b49d7f49` uses the namespace `BBP.Evaluations`. The 282 modules produced 3,007 axiom reports. All four kernel replays passed. The [external assumptions](../../lean/project/ASSUMPTIONS.md) still apply. The two supplementary series in the companion note are outside these counts.

## Scope

The local driver compiled 272 baseline modules and ten additional modules from an empty project object directory. It used the pinned dependency cache and ran one Lean process at a time with `-j4`. The expanded source files were prepared locally. All 282 module files and all four replay scripts were compared byte for byte with the independently expanded release sources. The recorded wall time covers compilation and replay, including local driver checks.

The comparison checked each new axiom list against the archived reports after translating the old evaluation namespace. It also checked the two coefficient exports, the list of 113 supplementary theorems and the kernel outputs. The archived transcripts and earlier run records are unchanged.

## Files

- [Summary](summary.json) gives the proof commit, tree, input digests and times.
- [Module receipts](modules.json) give the source, log and object SHA-256 digests, timings and report counts. The compiled objects are excluded from the repository.
- [Build log](build.log) records the order of compilation and kernel runs.
- [Verification archive](Windows-Evaluations.zip) includes the above records and all 286 compiler and replay logs. [Checksums](SHA256SUMS.txt) cover the files here.

To reproduce the verification, run `python -B reproduce.py --full --threads 4` from a fresh checkout of this release. The repository runner and the local driver use different working paths and log formats.
