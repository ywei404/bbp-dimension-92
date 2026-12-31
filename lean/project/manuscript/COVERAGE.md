# Formal statements and their scope

This guide accompanies the verification revision of *The 92-Dimensional BBP Space of Algebraic Multiples of π*. Section numbers refer to the English manuscript. Each name in the tables is a Lean declaration with the initial `BBP.` omitted. Its type specifies the variables, domains and hypotheses. Statements about the printed tables also require a check that the data in the source agree with those tables.

## Reading the catalogue

For row Rj or Dj the paper prints an integer vector C and a rational prefactor h. The coefficient function in a `HasSum` statement incorporates the factor h. The offsets of a block of length N run from 1 to N, and a block with a negative base retains its sign. The index i in `Full.rows` starts at zero and represents R(i+1). The 92 principal rows and twelve starred rows give 104 degree-one evaluations. The ten degree-two evaluations form a separate catalogue.

## Degree one

| Section | Formal statements | What to check |
|---|---|---|
| 1, 3–5, 7–10, Appendices A–B | `Full.attainable92`, `Full.independent92`, `Full.principal92`, `stars_catalogue` | Each principal row has a single-block representative. The 92 multipliers are independent over ℚ. The twelve additional evaluations need no independence assumption. |
| 2 | `Analytic.certifiedSum`, `Prime13.raw_hasSum` | The logarithmic filter and the implication from finite product and branch data to a convergent sum. The individual evaluations supply the data or use separate analytic arguments. |
| 6 | `Coordinates.baker_verified`, `Coordinates.integer_coordinate`, `Forced.products_of_coordinates`, `Forced.forced_factors`, `Forced.forced_factors_of_sum` | The factor follows from the product identities in separating rational coordinates. The second proof starts from an actual series evaluation with algebraic multiplier and obtains the coordinate identities. It allows arbitrary degree of H and any natural offset exponent ν in the factorization of the coefficient polynomial. |
| 7–9 | `Target.r31`, `Trace.r55`, `Trace.r56`, `Trace.r57`, `Trace.r58`, `sevenths_catalogue`, `Sevens.r92` | These examples locate the target, trace and higher-order arguments in the expanded source. The proof of `Full.attainable92` gives a case for every principal row. |
| 10–11 | `Full.rank92`, `Prime13.positive_orders`, `Prime13.prime_orders`, `Prime13.no_high_signed` | For each odd prime p and 1 ≤ a < p the existence statement is equivalent to membership in {3, 5, 7, 11, 13}. For p ≥ 17 the signed dyadic exclusion also covers finite rational combinations. |
| 12 | `Prime13.fourRadices_complete`, `Dimension.all_single_blocks`, `Dimension.four_span` | Nonzero algebraic multipliers force one of the four primitive radices. Single blocks give the union of the four spaces. Their rational span gives the sum. |
| 12 | `Dimension.four_exact`, `Dimension.global_dimension_92`, `Upper.QReduction.Projections.dimensions` | The local dimensions are 80, 9, 5 and 1. The last declaration includes the intersections and identifies the global space with the span of the 92 displayed multipliers. |
| 13 | `Plane.exact_plane`, `Plane.no_seventh` | Exactly six types supply new directions in the specified plane ℚ + ℚ√3. |
| 13, 15 | `Formal94.formal_and_evaluated`, `Formal94.relation_counts`, `Formal94.all_twelve_irreducible`, `Formal94.six_zero_classes` | The 104 formal series span a space of dimension 94. Evaluation has image dimension 92 and kernel dimension two. The twelve vectors resist a single proper exact lift. The last six classes vanish in the stated quotient by shorter identities. |
| 15 | `Grid.two_lengths`, `Grid.classes_independent`, `Grid.bbp_diff`, `Grid.bellard_diff` | The BBP and Bellard results refer to the presentation by shorter true blocks. The evaluation kernel has dimension one at (8, 16) and dimension two at (20, −1024). |

The prime-order proof in `OrderIff.lean` joins the upper bound to 34 positive cases. The rows for p = 3, 5 and 7 are R4–R5, R27–R30 and R43, R45, R47, R49, R51, R53. The remaining cases use R71–R80 and R81–R92. The nonzero trigonometric factor may vary with the exponent.

### The three searches in Section 6.1

The theorem `Forced.projection_components` starts from a sum with target $u^{2a}T\pi$, where $u^{2d} = c$ and the algebraic number $T$ is fixed by every automorphism fixing the roots of unity. It leaves the original coefficients in the residue of $2a$ modulo $d$ unchanged. Each other residue sums to zero separately. The theorem `Forced.three_applications` places the compressed polynomial $H$ of the retained coefficients in the space of multiples of $D$ of degree below 24. The following rows use the order of the factors in the manuscript.

| Row | (c, d) | Root exponents | Primes | Degree of D | Dimension over ℚ |
|---|---|---|---|---:|---:|
| R31 | (2, 3) | 9, 4, 5 | 5, 7, 13 | 10 | 14 |
| R35 | (3, 5) | 10, 4, 1 | 7, 13, 73 | 14 | 10 |
| R39 | (3/2, 5) | 3, 2, 4, 7 | 13, 7, 19, 61 | 16 | 8 |

The ten irreducibility proofs in `ForceDyadic.lean`, `ForceTernary.lean` and `ForceFraction.lean` apply `Forced.orbit_factor` to the indicated exponents. The divisibilities combine in `Forced.D2_forced`, `Forced.D3_forced` and `Forced.D32_forced`. The complement values are checked in `Forced.complement_values`. The theorem `Forced.three_complete` shows that every irreducible factor detected by the prime test divides the indicated product. The coefficients in the dyadic expansion are given by `Forced.dyadic_expansion`.

The last two columns follow from `Forced.degree_dimension_table`. The basis in `Forced.shift_basis` consists of the consecutive shifts of $D$ starting at exponent zero. The dimensions count candidate polynomials. Further logarithmic relations may hold after evaluation. The numerical discovery of the relations in Section 7 lies outside these statements.

## Degree two

| Section | Formal statements | What to check |
|---|---|---|
| 14 | `Pairs.complete_pairs`, `Pairs.paired_classification`, `Pairs.six_explicit` | The six primitive types exhaust the paired construction, with the indicated class of rational mixtures. |
| 15–16, Appendix C | `Evaluations.degree_two_catalogue`, `Second.seventh_family`, `Second.cubic_attained` | All ten sums are convergent and exact. D7 and its padded family lie outside the paired lifts. The cubic multipliers occur on one common grid. |
| 17–18 | `Evaluations.d9_sum`, `Evaluations.d10_sum` | These two unconditional evaluations use an alternative analytic argument. Their proof does not require the 34-row certificate of Section 18. |
| 19 | `Angle.angular_derivative`, `Second.two_block_cubic` | Both derivatives at zero and the two signed formulas with their correction terms. |
| 20 | `LogGrid.compact_exact`, `LogGrid.twenty_two`, `Second.thirteen` | The sum 22 counts coefficient directions on the eleven nonzero sectors. The span of the values has dimension at most 13 under the logarithmic zero (Z) alone. |
| 21 | `Second.paper_iff`, `Second.multiplier_field`, `Second.multiplier_dim` | For blocks satisfying (Z) and (C) the attainable multipliers form ℚ(∛2), of dimension three over ℚ. |
| 21 | `Second.rational_iff`, `Second.seven_types`, `Second.irrational_lifts`, `Second.unique_irrational_type`, `Second.signed_sixty` | The same two tests give seven primitive types for each nonzero rational multiplier. The unique primitive type for each irrational multiplier in the field is (120, 2²⁰). |
| 22 | `Period.linear_iff_injective`, `Period.GridData.bridge`, `Period.local_bridge`, `Period.conditional_classification` | On the given comparison system, injectivity on the specified finite span implies both tests for the original coefficients. The numerical classification requires the hypothesis on every grid. |
| 22–23 | `Period.Family.classification_of_preprint`, `Geometry.smooth_pair`, `Summand.Model.smooth_pair_summand`, `Period.Family.from_relative_pairs` | These are conditional implications. The two sufficient sets of external inputs are described below. |

The independent verification of the 34 five-term relations uses `Abel.logs_exist` for a common logarithmic splitting on the finite set of arguments in the degree-six field. The inversion, reflection and five-term identities are `Abel.inv`, `Abel.reflect` and `Abel.pent`. The local representatives and the gluing argument give the functional equation directly. The table in `PentTable.lean` includes the two eight-digit codes for each pair as natural numbers, with leading zeroes understood. `Pent.all_arguments` checks the five arguments for every row. `Pent.finite_certificate` compares the signed integer coefficients in an arbitrary abelian group. `Pent.certificate34` specializes the comparison to the corrected classes, with both formal signs of the quadratic generator. `Abel.exact_values` derives the three exact values of T using the trace and `Evaluations.Nine.both9`. The logarithmic moments and the cancellation of the two correction terms are checked in AbelMoments and AbelWeights. Abel.lattice derives the period lattice directly from the 34 relations. Abel.select_integer implements the final uniqueness test. Abel.printed_enclosures follows from the exact values. The independent 180-term proof below uses the finite calculations to deduce the same exact values.

The first period argument assumes the full injectivity assertion cited as Goel, Theorem 1.1(1), together with the specified comparison and restriction data. The geometric argument assumes the simultaneous orbit assertion cited as Theorem 7.3 of *Monodromy and algebraic relations among periods* and the density assertion cited as Goel, Proposition 4.4. The comparison systems, general results in cohomology, comparison isomorphisms and the initial dilogarithm comparison data enter as hypotheses. The file [ASSUMPTIONS.md](../ASSUMPTIONS.md) documents them. Neither route verifies the cited preprints or derives the general theory of mixed Tate motives from first principles.

## The independent 180-term proof of Section 18.3

The chain ending in `BBP.I180.cubic_difference` gives the difference of the two dilogarithm values by the interval argument. It uses no period conjecture and no earlier evaluation of the two irrational sums. In this section the namespace is `BBP.I180`.

| Step | Declarations | Result |
|---|---|---|
| Series | `cut`, `truncation`, `log_tail`, `li2_tail` | The terms have indices 1 through 180. The geometric majorant starts at 181. |
| Seven arguments | `tailG`, `tailT`, `realG` | The norm errors are at most \(288 E_1\) and \(1340 E_2\). At the real root the imaginary part of the logarithmic sum vanishes by conjugation. |
| Exact arithmetic | `gp_eval`, `pair_power`, `pair_eval`, `evalG180`, `evalT180` | Paired powers give the three coefficients in \(\mathbb Q[u]\). Each of the six reduced rational literals is checked by kernel reduction. |
| Endpoints | `machin`, `atan_bounds`, `pi_bounds`, `bracket`, `real_bound`, `pair_bound` | Consecutive arctangent sums of lengths 84 and 85 bound \(\pi\). Consecutive multiples of \(10^{-15}\) bound the positive cube root of two. |
| Intervals | `finiteChecks`, `transferG`, `transferT`, `G_interval`, `T_intervals`, `three_intervals` | The logarithmic imaginary part is less than \(10^{-3}\) in absolute value. The normalized real parts lie within \(10^{-3}\) of \(28,-14,-14\). |
| Branch and lattice | `productG`, `principal180`, `branch_zero`, `third180`, `cancellation180`, `orbit_lattice` | The product identity and the first enclosure choose the principal logarithm. The logarithmic trace, the splitting and the 34-row certificate give the lattice \((\pi^2/96)\mathbb Z\). |
| Conclusion | `select180`, `selected_values`, `cubic_difference` | Each interval contains one lattice point. Subtracting the resulting orbit values and dividing by nine gives \(H(q)-H(q\omega)=14\pi^2/3\) and \(H(q\omega)=H(q\omega^2)\). |

The seven arguments have the form \((r+is)u^e/8\), with \(u=1/x\) and \(u^3=2\). The paired computation changes the sign of \(i\) while fixing \(u\). For a nonreal embedding this is a field involution, distinct from complex conjugation. Reduction of \(u^{en}\) uses \(2^{\lfloor en/3\rfloor}u^{en\bmod 3}\). Real seeds occur twice with half the original weight. These conventions are justified before any numerical inequality is used.

The audit in `audit/Replay180.lean` replays the additional safe declarations and traverses the types and proof terms of the final result. It requires the 34-row certificate, the finite tests, both analytic tails, the two evaluations of the finite sums, the Machin bounds and the embedding inequalities. It rejects dependencies on the older moment evaluations, the earlier lattice and integer selection, the trace evaluation of \(T\), the former enclosures and the D9/D10 sum theorems. A separate traversal checks that the interval for \(T\) is obtained independently of the lattice. See `audit/kernel-180.txt` for the recorded tests.

The script `check_interval180.py` recomputes all seven arguments in the six-coordinate basis using rational arithmetic. It compares the resulting coordinates against the Lean literals and repeats the strict inequalities. Floating-point values appear only in the printed diagnostics. The proof in Lean does not import the Python calculation.

## Section 24 and reproducibility

The declaration `Regroup.tail_bound` gives the independent error estimate with the first nonzero offset. The accompanying computational programs check the printed data and rational enclosures. Those checks serve a different purpose from the exact evaluation theorems. The questions in Section 24.5 remain open in the manuscript.

The [project README](../README.md) gives the commands for the expanded development. The offline audit checks the saved records and their digests. Source replay recompiles the Lean proofs. A list of logical axioms alone cannot identify the mathematical hypotheses of a theorem. Inspect the declaration type as well as its axiom report.

The commit and digest in the manuscript identify the computational archive `BBP_Public_v13.zip`, dated 21 December 2026. They refer only to that release. The revised manuscript preserves all mathematical displays and all appendix entries from the English source of version 13. Its old source has SHA-256 digest `8caa3eaa8a1d467e7ebaa9de4d57605ec10d2e36a3e97e1ce8bed64c100139ed`.
