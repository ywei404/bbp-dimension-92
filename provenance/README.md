# Source provenance

[artifacts.json](artifacts.json) records the SHA-256 digests of the original input archives and the files used in this edition. The historical digests document provenance. Reproduction uses the files included here.

- [lean/](../lean/) reproduces the compact proof tree. Its [input manifest](../lean/COMPACT_SHA256.json) covers 871 files. The [expanded manifest](../lean/project/SHA256.json) covers the generated project.
- [programs/](../programs/) provides working copies of the 51 files in the [original version 13 supplement](../lean/project/BBP_Public_v13.zip). Section 24.4 identifies that earlier snapshot by commit `31fe269bb492eb053fec822ffe138fb9ebbf8fdd`. Its identifier applies only to the historical supplement. The original ZIP is a pinned input to the Lean table checks.
- [evidence/](../evidence/) contains the original baseline receipts and the Windows and Linux verification records. Old platform transcripts are kept separately from this distribution.
- [paper/](../paper/) documents the origin of the typeset copy and manuscript.

## Source identifiers and verification records

The expanded manifest covers 843 inputs. All 272 module transcripts and all three baseline replay reports match the [Windows run](../evidence/windows-evaluations/README.md) byte for byte. The [edition record](../lean/project/audit/edition.json) supplies the earlier hashes for changed files and two bridge modules. The verifier reconstructs the digest of the original manifest, checks the historical JSON receipts against it and compares new compiler output with the current references directly. The mathematical sources and replay code are unchanged from the Windows run.

The [supplement digests](supplement.json) identify the two text edits in the working copies, a shorter README and a shorter comment in the sample Lean file. The remaining 49 files match the pinned ZIP byte for byte. The computational checks use the original archive.

## Adapted Baker formalization

The original [third-party notice](../lean/project/THIRD_PARTY.md) credits Michail Karatarakis and identifies the revision and adaptations. The [Apache 2.0 text](../lean/project/LICENSE-Baker.txt) accompanies the adapted source.

The historical path `records/BakerSources.json` in the notice refers to the [18-file digest list](BakerSources.json), recovered from the earlier BBP Lean Upper v6 archive. The compact tree preserves the [Baker proof](../lean/SharpBasis/03_BakerProof.lean.in) and the [BBP specialization](../lean/SharpBasis/04_OrbitDescent.lean.in) within parts of the generated `SharpBasis.lean`. The digest list records the upstream files before adaptation.
## Distribution records

The commit identifiers in the platform records refer to the verification runs before this distribution was prepared. The two runs share the same 282 Lean sources and four replay programs. The Linux launcher revision differs from its successor only in the two guides, launcher script and packaged launcher. The accompanying records document the proof inputs independently of a repository address.

The distributed Windows archive replaces the original repository link in its guide with a plain revision identifier. Its compiler and replay transcripts, build log, receipts and summary are unmodified. The Linux transcript abbreviates the home directory to `~`. Its summary is unmodified. The standalone verification launcher includes the same inputs listed in [its manifest](../launcher/inputs.json).
