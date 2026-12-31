# Linux verification of the evaluation lemmas

**PASS** · Linux x86-64 · Lean 4.37.1 · 4 threads · 2 h 33 min 46 s

The run began on 30 December 2026 at 23:23:59 and finished on 31 December at 01:57:45 (UTC+13). The [launcher summary](summary.json) reports exit code 0. The [transcript](build.log) records 21 computational checks, 282 modules, 3,007 axiom reports and four successful kernel replays.

The launcher checked out commit `90cfba2bba00a3b9c080a103e45328807777a972` with Git tree `494870dcb35626249479ff90a44f404038502bfd`. These are historical identifiers of the verification inputs. The driver compared 282 source files and four replay programs with the [Windows records](../windows-evaluations/README.md). The two runs used identical proof sources in separate packaging revisions.

| Replay | Modules | Constant entries |
| --- | ---: | ---: |
| ReplayFinal | 55 | 2,607 |
| Replay | 37 | 1,257 |
| Replay180 | 15 | 190 |
| ReplayReview | 10 | 530 |

All four replay transcripts match the Windows transcripts. The final replay recovered 113 supplementary theorems. The 3,007 reports consist of 2,894 baseline reports and 113 additional reports. The recorded dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. The [comparison and period hypotheses in Sections 22 and 23](../../lean/project/ASSUMPTIONS.md) remain explicit. The two additional length-40 series in the companion note are outside this verification.

## Recheck the records

From the repository root, run the following commands with Python 3.10 or later.

~~~sh
python3 -B reproduce.py --records
python3 -B evidence/linux-evaluations/verify.py
~~~

The first command regenerates the sources and checks archived evidence. The second checks the Linux summary, module sequence, replay transcripts and Windows axiom lists. The Linux transcript records the verifier's aggregate results. Individual compiler logs for all modules are in the Windows archive. These commands do not recompile Lean.

The summary preserves the original bytes. In the transcript, a home directory prefix is replaced by `~`. The [checksums](SHA256SUMS.txt) refer to the distributed copies.
