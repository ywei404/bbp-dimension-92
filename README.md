# The 92-Dimensional BBP Space of Algebraic Multiples of π

Verification revision of manuscript v13, 27 December 2026 · Compact Lean edition v13r3

[Read the paper (PDF)](paper/BBP_Dimension_92.pdf) · [TeX source](paper/BBP_Dimension_92.tex) · [Proof map](lean/project/manuscript/COVERAGE.md) · [Hypotheses](lean/project/ASSUMPTIONS.md) · [Verification guide](launcher/README.md)

Yuchen Wei · University of Auckland

The paper studies degree-one BBP representations of `λπ` with λ real algebraic, rational coefficients, arbitrary finite length and one signed rational base of absolute value greater than one. A single block realizes the union of the four multiplier spaces. The four base families give multiplier spaces of dimensions 80, 9, 5 and 1. Together they span a space of dimension **92** over the rationals. The formal series span has dimension 94 with a two-dimensional kernel under evaluation.

The repository also contains ten degree-two evaluations. The classification of arbitrary numerical identities in degree two depends on explicit comparison and period hypotheses. In particular, the relevant result of the cited preprint is an input to the conditional argument. See [Sections 22 and 23](lean/project/ASSUMPTIONS.md) for the exact assumptions.

## Selected formulas

[Companion note (PDF)](paper/Selected_BBP_Formulas.pdf) · [TeX source](paper/Selected_BBP_Formulas.tex)

The note collects seven degree-one and three degree-two evaluations from the paper. A separate supplement presents two length-40 series for ζ(3) and β(2) found by numerical search. It cites the underlying polylogarithmic identities and reports numerical checks. The two supplementary series are outside the Lean verification counts.

## Verification of the current sources

The Lean sources use the namespace `BBP.Evaluations`. The reference logs come from the clean Windows build of these proof files. The [verification guide](evidence/README.md) explains how the verifier checks current outputs and historical digests separately.

## One-click verification

[Download the launcher ZIP](launcher/BBP_OneClick_v13r3.zip?raw=true) · [Inspect the scripts](launcher/) · [Setup and troubleshooting](launcher/README.md)

Extract the entire ZIP and open the **BBP_OneClick** folder. If you have a full checkout, run the scripts directly from **launcher/**. Both routes use the same pinned files. No GitHub account is required.

| System | Start |
| --- | --- |
| Linux Mint, Ubuntu or Debian | Open a terminal in the folder and run `bash start.sh` |
| Windows 10 or 11 (x64) | Double-click `Windows.cmd`. Setup uses WinGet. |
| macOS | Open `macOS.command` or run `bash macOS.command` in Terminal. Setup uses Homebrew. |

The launcher checks for missing tools and copies the verified input snapshot into a new directory. It checks each file against a pinned SHA-256 manifest before running any verification code. It runs 21 computational checks, compiles 282 modules with four Lean threads per module and runs four kernel replays. The Lean and Mathlib dependencies require internet access on first use. To test local changes, use the manual commands below.

Keep the terminal open and the computer awake. The progress bar counts confirmed modules, so it can stay at 0 during setup and at 281/282 during final checks. **100% requires the final Lean success message and a zero exit code.** Each run saves `build.log` and `summary.json` under `BBP-Runs/<run-id>/` in your home directory. Earlier runs are preserved.

The verification covers 272 original modules, eight additional proof modules, one combined import and one grid audit. The 3,007 axiom reports include 2,894 baseline reports and 113 additional reports.

## Windows and Linux verification

The Windows proof revision passed a clean four-thread build with Lean 4.37.1 in 4 h 17 min 40 s. All 282 modules, 3,007 axiom reports and four targeted kernel replays passed. The exact Lean source files and four replay programs are unchanged. The offline checker verifies them against the Windows receipts. An [independent Linux run](evidence/linux-evaluations/README.md) completed in 2 h 33 min 46 s with exit code 0 on the same proof inputs. It passed the same module and axiom checks. Its four kernel replay transcripts match the Windows outputs.

[Linux build log](evidence/linux-evaluations/build.log) · [Summary](evidence/linux-evaluations/summary.json) · [Cross-platform check](evidence/linux-evaluations/verify.py)

[Windows report](evidence/windows-evaluations/README.md) · [Summary](evidence/windows-evaluations/summary.json) · [Logs and receipts](evidence/windows-evaluations/Windows-Evaluations.zip?raw=true)

## Manual verification

Run one of these commands from the repository root. Each row includes the checks above it.

| Command | What it checks | Requirements |
| --- | --- | --- |
| `python -B reproduce.py --records` | File digests, fresh source generation, archived Lean reports, coefficient tables and exact interval checks | Python 3.10+ |
| `python -B reproduce.py` | The 21 computational checks using the revised manuscript | Also Node.js |
| `python -B reproduce.py --full --threads 4` | Fresh Lean compilation of 282 modules and four kernel replay programs | Also Git, Elan with Lake, and access to the pinned Lean and Mathlib dependencies |

The first two commands work offline. Use Python with assertions enabled. No pip or npm packages are needed. The reference versions for the computational checks are Python 3.12.14 and Node.js 24.22.3. On systems where Python 3 is named `python3`, substitute that executable.

For an independent build, use a fresh clone in a short local path. Record the result of `git rev-parse HEAD` with the log. The full command generates [the compact sources](lean/README.md) into `lean/build/`, retrieves the Mathlib cache and runs the verifier under Lake. Lean and Mathlib are pinned to v4.37.1. A first run needs network access. The verifier runs one project module at a time with four Lean threads by default and writes fresh project objects in temporary storage. The first module, SharpBasis, can take much longer than later modules.

A successful full run ends with `PASS  282 clean Lean modules, 3007 axiom reports and four kernel replays.` The offline modes check the recorded evidence without invoking Lean. The verifier checks an existing generated tree before reuse. If that tree contains local edits, preserve them and use a fresh clone for comparison.

## Repository guide

| Path | Contents |
| --- | --- |
| [paper/](paper/) | Revised English manuscript and a 130-page review PDF |
| [programs/](programs/) | Computational supplement, including [degree one](programs/catalogue.json), [full vectors](programs/vectors_full.json) and [degree two](programs/degree_two.json) |
| [lean/](lean/) | Compact Lean sources, generators, pinned dependencies and audit programs |
| [Manuscript proof supplement](bridges/README.md) | Eight proof modules, a combined import and the grid audit. See the [statement review](bridges/review/README.md) for Lemmas 10 and 16 and the explicit premises in statements 35–38. |
| [Baseline proof entry point](lean/project/I180All.lean) | Imports [the main results](lean/project/BBPFinal.lean) and [the interval argument](lean/project/I180Final.lean) |
| [evidence/](evidence/) | Windows and Linux records, build receipts and historical baseline digests |
| [provenance/](provenance/) | Input hashes, source history and third-party attribution |

The [archived computational supplement](lean/project/BBP_Public_v13.zip) is preserved byte for byte as cited in §24.4. The working copy has [two documented text changes](provenance/supplement.json). Its four historical Lean files support those checks. The full development spans `lean/` and `bridges/`. The root runner copies the supplement and the revised TeX into a temporary directory. The optional PDF tests in the archived supplement target the earlier edition. Use the commands above for this revision.

To inspect the generated proofs without compiling them, run `python -B lean/compact.py` from the repository root and open `lean/build/` in your editor. If a replay fails, keep the first error message and the name of the module being compiled.

## Release files

The [input manifest](launcher/inputs.json) pins the source snapshot. The bundled scripts and [launcher guide](launcher/README.md) match their checked-in copies. Each verification runs in a fresh directory.

Keep the root `.gitattributes` file when moving the project. It prevents Git from changing line endings in files whose exact bytes are checked. The generated build directory and dependency caches are excluded from version control.

## Authorship and scope

Yuchen Wei set the research direction and posed the classification problems. ChatGPT and Codex contributed substantially to the proofs, verification code and drafting. The manuscript describes the respective contributions. Independent review is still needed for the correspondence between the paper and the formal statements, the conditional hypotheses and any claims of priority.

## Citation and third-party code

Citation metadata is available in [CITATION.cff](CITATION.cff). When reporting a reproduction, include the Git revision and the command used. The adapted Baker files retain [their attribution](lean/project/THIRD_PARTY.md) and [Apache 2.0 license](lean/project/LICENSE-Baker.txt). This snapshot specifies no project-wide license.
