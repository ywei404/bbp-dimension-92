# Manuscript and Lean supplement

This supplement covers Lemmas 10, 13, 14, 16 and Propositions 30 and 31 of the v13r3 manuscript. The eight proof modules use the pinned `I180All` environment. [PaperBridges.lean](PaperBridges.lean) imports all eight together. The [review](review/README.md) includes the source references, proof checks and PDF comparison. The original receipts remain unchanged. The [edition record](../lean/project/audit/edition.json) identifies the source digests used by the earlier runs.

The [statement index](coverage.csv) uses the shared numbering of the manuscript. Its 38 entries comprise 16 direct matches and 12 combined matches, six results with supplemental proofs, and four explicitly conditional results. These are categories of correspondence between the paper and the code. The index does not assert that every sentence in the paper was formalized.

## Proofs

| Statement | Source and principal declarations | What to check |
|---|---|---|
| Lemma 10 | [OrbitWitnesses.lean](OrbitWitnesses.lean) · `realized_small_iff` | Five explicit polynomials provide orbit witnesses. The resulting equivalence quantifies over both the order and norm. |
| Lemma 13 | [LocalChain.lean](LocalChain.lean) · `paper_local_test`, `paper_maximal_product` | The exception ranges over orders $n\ell^j$ for $j>0$. The product takes one representative per maximal orbit. Order one uses the odd part of $T$. |
| Lemma 14 | [GridEstimate.lean](GridEstimate.lean) · `paper_fourier`, `endpoint_form` | The displaced frequencies are $1+hj$. The proof transports each nonzero frequency, bounds the tails, counts gcd classes by the totient, and uses Fourier inversion and Parseval. It permits a zero value of the series for a nonzero vector. |
| Lemma 16 | [Frobenius.lean](Frobenius.lean), [CharacterLift.lean](CharacterLift.lean) · `kronecker_nullity`, `prescribed_action` | The matrix evaluates the rows on shifts of a monic complementary factor. Its nullity bounds the dimension of the rational logarithmic preimage. The data record provides dimensions and parameters. No finite list of radices or successful row test is assumed. |
| Proposition 30 | [LocalTable.lean](LocalTable.lean) · `enumerates`, `trace_identity`, `analytic`, `value_row*` | Fourteen orbit polynomials select the inverse roots on their individual grids. Fourier inversion verifies all integer power traces. Each of the twelve rows has an even and an odd complex dilogarithm evaluation. |
| Proposition 31 | [LogIntegrals.lean](LogIntegrals.lean) · `complex_identity`, `integral_Z8`, `integral_ZR`, `integral_ZI` | Dominated convergence justifies integration on $(0,1]$. The left endpoint has measure zero. The results are $\pi^2/32$, $3\pi^2/80$ and $-G/5$. |

In Lemma 14, `K` is specified by divisibility, coprimality and maximality under divisibility. `paperC` gives 4, 4, 6 and 8 at the four retained radices. `endpoint_form` records how the nonzero and support tests transform under a common nonzero scale.

For Lemma 16, `radicand_spec` gives the squarefree part of UV. The discriminant is d for d congruent to one modulo four and 4d otherwise. Since N is even, every unit modulo lcm(N, Δ) is odd. Its Kronecker symbol equals the Jacobi symbol used by `paperSign`. The proof of `character_lift` uses a single rational automorphism for the phase and the square root. It treats the prime two by eighth roots, all odd primes by quadratic Gauss sums and reciprocity, and products by induction. The theorem `kronecker_nullity` supplies the prescribed signs directly to `paper_nullity`. Its hypotheses impose the paper's unit condition and the restrictions on q. The formulas for the Fermat quotient and the logarithm coefficients remain in Frobenius.

Proposition 30 uses the paper's normalization $N S_2$. The labels `2`, `3`, `32` and `43` denote the radices $2,3,3/2,4/3$. The row number restarts for each radix. For example, `value_row2_4_odd` gives $-4G/3-5J/6$. The sign in `localValue` selects the real projection at $1$ and the imaginary projection multiplied by $i$ at $-1$. The declarations `catalan` and `clausen` connect both constants to their sine series. All numeric polynomial identities and row equalities are checked in Lean.

## External inputs in Sections 22 and 23

[PeriodLinks.lean](PeriodLinks.lean) keeps each external input as an explicit argument. The original [assumption inventory](../lean/project/ASSUMPTIONS.md) specifies the comparison systems and cited results.

| Statement | Scope |
|---|---|
| 35 | A local period premise and algebraicity imply the first-order zero and the second-order certificate for the same coefficient vector. The signed reduction uses a doubled grid for a negative base. |
| 36 | `tests_and_classification` assumes the period condition on every positive grid. A single grid gives only a local result. |
| 37 | Smoothness is unconditional. `smooth_and_split` takes the relative theory and its exactness, product, direct-image and comparison data to obtain the splitting and comparison occurrence. |
| 38 | `Family.via_relative_models` uses the simultaneous orbit and density inputs with the supplied relative models and groups. The separate `Family.via_preprint` route takes full comparison data and the injectivity premise attributed in the manuscript to Goel, Theorem 1.1(1). |

The two routes are alternatives. The cited preprints and the general construction of the comparison systems remain external. An axiom report checks the proof of an implication. It does not certify the truth of a premise.

## Verification

Run the commands from the repository root with Python 3.10 or newer. On Windows, `py -3` may replace `python3`.

Check the saved source hashes, logs and all 111 public theorem reports without compiling.

```sh
python3 -B bridges/check.py --records
```

For a fresh Lean build with Elan, Git and network access, run the following command. Choose a new log directory for each run.

```sh
python3 -B bridges/check.py --threads 4 --logs bridge-run
```

The script expands the compact project, obtains the pinned dependency cache, validates all 272 baseline source hashes, and builds those modules into temporary storage. It then builds the eight supplementary modules and their combined import. Each Lean process uses four threads by default. The script runs one process at a time, writes logs as it proceeds and exits on a failed check. For all 282 modules, including the grid audit and all four kernel replays, run `python3 -B reproduce.py --full --threads 4` from the repository root.

For incremental development, run inside a pinned Lean environment with the Mathlib dependencies on `LEAN_PATH`. Supply a trusted directory of compiled baseline objects and the corresponding expanded baseline sources.

```sh
python3 -B bridges/check.py --threads 4 --objects OBJECT_DIRECTORY --source EXPANDED_SOURCES --logs bridge-run
```

The [Windows receipt](evidence/verification.json) records the incremental path with Lean 4.37.1 and four threads. The run reused baseline objects after all 272 source files matched the release manifest. It compiled all eight supplementary modules and their combined import from source. The checker accepts only `propext`, `Classical.choice` and `Quot.sound` in theorem reports. The empty log for the combined import means Lean emitted no diagnostics. Its exit code and source digest are recorded separately.

The original baseline manuscript SHA-256 is `62114079c103030e0539a5521ef2bde9d57d2955be034e4002c2fe115937df8c`. The contact update on 31 December 2026 changed only the email address in the manuscript. The current TeX SHA-256 is `569e3a85f47d660268d6c1db10b4a527d1b9bdfc82d12f390a399303733f816a`. The supplement has its own verification record. Existing release receipts and the earlier Linux build cover the baseline only.

A [repeat run](evidence/second-run.json) produced identical output logs for all nine files. The [independent review](review/checks.txt) also compiles the two grid normalization lemmas and replays the combined development above I180All.
