# Verification for The 92-Dimensional BBP Space of Algebraic Multiples of π

Preprint version 13, 21 December 2026.

## Run the computational checks

Extract the entire code archive or check out the corresponding Git commit. In the directory containing this file, with Python and Node.js on PATH, run

    python verify.py

The reference environment uses Python 3.12.14 and Node.js 24.22.3. This command uses the Python standard library and Node.js without npm packages. Leave Python assertions enabled. A successful run ends with “All selected checks passed.” It checks finite computations, formula transcriptions, interval enclosures and numerical consistency tests. The analytic implications are proved in the paper. No computation in this package establishes the period hypothesis (L).

The standalone snapshot includes verification_input.tex, a collection of displayed equations, headings and tables. This file is input data. To check the full source, place BBP_Dimension_92.tex beside verify.py. The programs automatically prefer it. To regenerate the excerpts from the full v13 source run python fixture.py.

## Optional checks of the distributed edition

Place BBP_Dimension_92.pdf and BBP_Dimension_92.tex beside verify.py. Both are included in the full verification archive. Run

    python -m pip install -r requirements-pdf.txt
    python verify.py --pdf

This adds PDF readback and link checks for the 129-page review PDF. The PDF was typeset with ReportLab and KaTeX. The corresponding LaTeX source can be used for editing. A native TeX build will have different pagination and coordinates. Use the supplied PDF for the geometry tests.

## Formal checks

The four files in lean/ have a separate Lean Web record. See lean/README.md and lean/RunRecord.txt for the scope and provenance. These checks cover selected results only. They leave the dimension proof and the degree-two classification outside Lean. The local configuration requests Lean 4.37.1 and Mathlib v4.37.1. With Git and Elan installed, first prepare the dependencies and run the four files with

    python lean/replay.py --prepare

This needs network access on first use. The launcher protects existing logs. If repeating preparation, pass a fresh path using --log. To include the prepared Lean checks without PDF readback, run python verify.py --lean. With both the paper and the prepared dependencies, run all three groups with

    python verify.py --all

The bundled v13 logs cover the computational checks and the distributed edition. An independent Lake run has not been recorded for this release.

## What to retain

| Files | Purpose |
| --- | --- |
| verify.py, check_*.py, paper_input.py, fixture.py, verification_input.tex | Entry point, checks and the excerpts read by those checks |
| catalogue.json, vectors_full.json, row_ids_v8_to_v9.csv | 104 degree-one rows, full vectors and the historical identifier map |
| degree_two.json | Seven rational types and three representatives on the shared length-120 grid |
| certify.py, audit.py, check_bound.py | Certificates, numerical enclosures and prime-order checks |
| check_dimension.py, univ_bound.py, verify_binary.js, tern_all.js, frac_verify.js | Universal sieve and ranks for the remaining four radices |
| cubic_verify.py, bbp_cubic_abel.txt, odd_bounds.py, h1_check.py, direct_test.csv, mixed_coefficients.csv | Degree-two identities, bounds and auxiliary tests |
| lean/ | Four modules, toolchain, Lake project, replay program and historical record |
| requirements-pdf.txt, .gitattributes, .gitignore | PDF dependency and repository configuration |

The D8 vector lifts D2. D9 and D10 give the two cubic directions. The seven-type statement for rational multipliers in the paper assumes (Z) and (C). The conditional classification for arbitrary blocks requires the stated period hypothesis. Matching intervals alone cannot prove equality.

## Snapshot integrity

Section 24.4 identifies the exact code archive BBP_Public_v13.zip by its SHA-256 digest and its Git commit. The commit is also stored in the ZIP comment. The separate full verification archive includes SHA256SUMS.txt and BBP_v13.bundle. The latter preserves the original Git commit and contains only this verification tree. After extracting the full archive, restore it with

    git clone BBP_v13.bundle bbp-verification
    git -C bbp-verification rev-parse HEAD

Compare the printed commit with Section 24.4. Recommitting a ZIP extraction produces a different identifier. Repacking files may change the archive digest even when the contents are identical.
