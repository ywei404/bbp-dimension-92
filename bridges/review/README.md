# Manuscript and Lean review after Lemmas 10 and 16

30 December 2026 · v13r3 · Lean 4.37.1 on Windows · four threads

The table of Lean identifiers follows the current namespace. Archived run times and proof transcripts refer to the earlier source revision.

The 38 numbered statements now have 34 matches and four deductions with explicit external premises (35–38). The proofs for Lemmas 10 and 16 now include existence of all five exceptional orbits and the prescribed character for every allowed unit. All 120 catalogue entries agree with the checked data. The main dimension theorem has its own proof.

## Review index

| File | Contents |
|---|---|
| [statements.csv](statements.csv) | All 15 theorems, 16 lemmas and 7 propositions in manuscript order, including PDF page, TeX lines, scope, review notes and Lean references |
| [series.csv](series.csv) | Every R, D and L row with its multiplier, normalization, proof locator and decimal diagnostic |
| [other-results.csv](other-results.csv) | Selected results in the body of proofs and surrounding text, including formal rank 94 and the 180-term enclosures |
| [checks.txt](checks.txt) | Output of the data checks, PDF checks and Lean replay in this review |

The [crosswalk](../coverage.csv) separates 16 direct matches, 12 combined matches, six statements with supplementary proofs and four conditional deductions. A statement can use several declarations. The review compares hypotheses and conclusions even when the Lean proof takes a different route.

## Findings that affect interpretation

**Lemma 10, page 48.** In [OrbitWitnesses.lean](../OrbitWitnesses.lean), each of five integer polynomials supplies a complex root. Lean checks the order of the phase, constructs the orbit and proves that its norm divides the absolute value of the polynomial at one. This rules out a primitive divisor. The classification in SharpBasis then determines the exact norm. The equivalence `realized_small_iff` includes both the classification and existence for (1, 1), (4, 1), (6, 3), (12, 1) and (20, 5).

**Lemma 16, page 61.** In [CharacterLift.lean](../CharacterLift.lean), write UV as a square times a squarefree d. Set Δ equal to d if d is 1 modulo 4 and to 4d otherwise. Since N is even, a unit u modulo lcm(N, Δ) is odd. Its Kronecker symbol equals the Jacobi symbol used in `paperSign`. The proof of `character_lift` uses the action on eighth roots at 2 and quadratic Gauss sums with reciprocity at odd primes. One automorphism sends the phase to its u-th power and acts on the square root by this sign. The proof of `kronecker_nullity` supplies that action to [Frobenius.lean](../Frobenius.lean) for arbitrary admissible parameters. It requires no extra compatibility premise.

An independent integer calculation tested all 526 certificates against the printed coefficient equation modulo the grid polynomial. For each positive row label it computed the sign by the Jacobi symbol and evaluated the floor and residue in the paper directly. All 11,768,604 entries across 13,527 selected positive rows matched the recurrence in `lean/minors.py`. The zero and negative labels have separate eligibility checks. These finite Python checks complement the general Lean proof.

**Sections 22 and 23, pages 102–104.** Lemma 35 uses the local comparison and period input. Theorem 36 requires uniform input on the positive grids and signed descent. In Lemma 37 smoothness is proved directly. The splitting and comparison use the supplied cohomological system. Proposition 38 needs the specified orbit and density assertions together with model data. The alternative preprint route uses its own full comparison data and injectivity premise. See [the input specification](../../lean/project/ASSUMPTIONS.md). This review did not establish the external assertions. The certified results in 32–34 remain distinct from the unrestricted numerical classification in 36.

## Additional checks

- **Lemmas 13 and 14.** The local exception uses a positive prime-power quotient, the odd part at order one and one representative per maximal orbit. [CanonicalGridCheck.lean](CanonicalGridCheck.lean) checks the passage from the manuscript coefficients to the Fourier support at N = Mh. It covers the wraparound when h = 1. Both audit lemmas compiled and passed kernel replay.
- **Lemmas 15 and 29.** The paper has 249 order-two and 237 higher candidates. The 483 entries of the Lean rank catalogue match the corresponding paper tuples exactly. The two analytic cases (5,1,3) and (7,5,3) occur in `case_three`. The remaining (676,675,181) with E = 6 is removed by `Slice.endpoint_cost` and `Slice.below_512`. The bound h < 15g with g dividing 12 forces h < 181. This step feeds `survivor_data` before `higher_witness`. The zero case has its own `ZeroSlice.small` argument. The paper's 484 full-rank calculations and Lean's 483 certificates are consistent.
- **Modular computations.** Every one of the 292 second-sieve rows has a matching Lean certificate with the same radix, h, E, D, prime and rank. The expanded collection has 525 distinct radix and h pairs plus a second certificate at h = 1429. The paper uses 1013 only at (3/2,181). The expanded family also requires 1013 at (2,9367), (2,13889), (2,18241) and (3/2,1991). In each case 1009 divides the denominator-test difference. The remaining certificates use 1009.
- **Propositions 30 and 31.** Exact traces and rational linear combinations match 14 orbit polynomials, 12 local vectors and 24 even and odd values. This includes the negative powers in the second 3/2 vector. The three real integrals and the complex identity have individual Lean proofs.
- **Catalogue.** The two coefficient exports were run again and matched the archived output. The checks cover 46,633 positions including zeros, 4,494 nonzero entries, six angle pairs, 34 signed triples, the mixed blocks and all D8–D10 positions. A separate 160-digit series evaluation gave a largest observed absolute residual of about 6.19 × 10⁻¹⁰⁹ at R2. The geometric truncation bound is below 10⁻¹⁰⁵ for every row. Decimal roundoff is not enclosed by that bound. The diagnostic is independent of the exact identities.
- **PDF and TeX.** The 130-page review PDF was typeset separately. All heading locations, the R and D coefficient pairs, and the six L vectors were checked. The L radicals were inspected visually on page 67. All 438 labels, 241 hyperlink targets and 26 bibliography keys are unique and all checked uses resolve. The old optional `programs/check_links.py` stops on the current TeX layout. Four R references in Section 24.1 and D9 and D10 in Section 24.3 are plain text in TeX. The PDF links them to the intended rows. [pdf_review.py](pdf_review.py) checks the actual destinations for this edition. The six plain references would benefit from explicit links in a future TeX edition.

## Verification boundary and reproduction

The offline audit checked 272 baseline build records and 2,894 archived axiom reports. Before reusing the Windows cache, we compared every expanded source and every compiled baseline object with its SHA-256 receipt. The three baseline kernel replays for 55, 37 and 15 modules reproduced their archived output. This review reused all 272 baseline objects.

The supplement was compiled from source. The independent review driver compiled the eight proof modules, their combined import and the grid audit. It recovered 111 supplemental theorem names and both grid audit theorems by kernel replay above the imported I180All environment. The 530 constant entries include generated declarations. All 113 axiom reports use only the permitted standard axioms. Explicit mathematical premises still appear in the statements of the conditional results.

The review concerns mathematical correspondence and selected surrounding computations. It does not certify every sentence, every PDF glyph or the truth of outside papers. The table identifies the original review files and the files distributed after the contact update on 31 December 2026. Only the email address, its link and the placement of the address changed in the paper.

| Input | SHA-256 |
|---|---|
| Original TeX | `62114079c103030e0539a5521ef2bde9d57d2955be034e4002c2fe115937df8c` |
| Original PDF | `eda09193bced1fc7028711af974d21837a193dfd019b2eab8b54e52d5366f8bb` |
| Current TeX | `569e3a85f47d660268d6c1db10b4a527d1b9bdfc82d12f390a399303733f816a` |
| Current PDF | `23c6a316de796636220912319d35f7a956b1874c0925a0f3564066d9cea69498` |

Run from the repository root with Python 3.10 or newer. The PDF check additionally uses pdfplumber and pypdfium2. Run Python with assertions enabled.

```sh
python -B lean/compact.py
python -B bridges/check.py --records
python -B bridges/review/audit.py
python -B bridges/review/pdf_review.py
```

To check the proofs from fresh project objects, start from the repository root and use the pinned Lean toolchain. The following command sequence deliberately rebuilds all 272 baseline modules before replaying the additional proofs. To repeat the cached review, append `--objects PATH_TO_TRUSTED_OBJECTS` to the last command. The directory must contain the matching baseline .olean files. Source hashes alone cannot authenticate compiled objects.

```sh
cd lean/build
lake exe cache get
lake env python -B ../../bridges/review/proof_check.py
```

The full reproduction command and updated launcher include all 282 project modules and four kernel replays. The earlier Linux run of the 272-module baseline excludes this supplement. A new run must reach the 282-module success message to count as a full verification of this edition.
