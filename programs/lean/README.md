# Replaying the Lean 4 checks

Each of the four delivered files was accepted individually in the stable Lean Web environment displaying Lean 4.37.1. The same sources were compared with the editor text, ignoring platform line endings. RunRecord.txt is a normalized record of the observed declarations and axiom reports, with local SHA-256 digests. It is not a shell log. No Lean executable was available on the machine used to assemble the manuscript. The independent local Lake replay below has not been run there.

## Local replay

From this directory with Elan, Git and Python installed, run

    python replay.py --prepare

This checks Arithmetic.lean and PrimeMinors.lean with Std, then requests Mathlib v4.37.1 and its cache through Lake and checks the two analytic files. The first preparation needs network access. With dependencies present, use a fresh log name.

    python replay.py --log second-run.log

To check just the finite results, run

    python replay.py --std-only --log finite.log

The four files are self-contained relative to their imports. They can also be loaded individually in Lean Web using the stable release with Mathlib. Allow time for the ten separate 1,000-case computations.

## Catalogue numbering

The source files and the recorded compiler output are preserved exactly as checked. The historical namespace BBP.R157 corresponds to R21 in this edition. The Euler example previously catalogued as R5 is now R2. The crosswalk in ../row_ids_v8_to_v9.csv applies to the earlier names in the unchanged source files and run record. All row references in the description below use the current numbering.

## What is proved

- Arithmetic.lean checks 37 principal declarations in the namespaces BBP.Finite, BBP.Fifth and BBP.R157 using integer lists. These include the three factorizations, twelve quotient products, the two polynomial steps for the R31 zero relation, the cubic and seventh-root identities, two scaled minors, the bounded fifth-root search and the corrected R21 products and first offset.
- PrimeMinors.lean evaluates nine explicit 7 by 7 integer determinants modulo the primes from 17 through 47. All use decide +kernel. The axiom reports list propext and Classical.choice. The Python script check_bound.py builds the matrices from the polynomials, matches all entries to this file and independently computes the residues by permutations.
- BBPAnalytic.lean checks 11 principal declarations. In particular column proves a one-based reindexing valid even for the last offset. The theorem bbpSeries handles the whole finite vector, liftProduct proves the integer branch criterion and certifiedSum combines the finite certificates into an infinite sum. The theorem madhava proves R1 directly.
- BBPEuler.lean checks two principal statements euler and originalBBP. Both are HasSum statements including convergence. Their proofs use the real and imaginary parts of a logarithm and the independent power series for log 2.

Each of the 59 designated results has a #print axioms command. Additional helper declarations are checked while processing these files. None of the files adds an axiom, uses native_decide or contains an unfinished proof. These 59 declarations include auxiliary arithmetic results and general theorems.

## Scope

Arithmetic.lean checks the concrete list equalities after clearing denominators. Their interpretation in the polynomial quotients and the argument bounds are explained in the paper. In certifiedSum the weight decomposition, product equalities and lift bounds are hypotheses. Except for R1 and R2, the 104 individual catalogue sums have not been formally connected end to end to their targets. The classical base-16 formula is an introductory example outside the 104 rows. The proof of independence and the general number-theoretic reduction in Theorem 7 are mathematical proofs outside Lean. The determinant evaluations use a recursive definition of Laplace expansion. Its general equivalence to a library determinant and the link from the polynomial expressions to the given matrices are outside the formal proof.
