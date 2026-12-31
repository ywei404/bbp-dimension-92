import Section15
import AdmitSums

/-! # Joint entry point for the two classification results -/

namespace BBP.Pairs
open BBP.Mix BBP.Transform

/-- All paired realizations carry the analytic value π². Conversely, the
realized signed types are exactly the lifts of the six displayed rows. -/
theorem paired_classification (N : ℕ) (B : ℚ) :
    (0 < N ∧ 1 < |B| ∧ ∃ g : ℕ → ℚ, Combination g 1 ∧ Period g N B ∧
        HasSum (term 2 B N g) (Real.pi^2)) ↔
      ∃ i : Row, Lifts (len i) (base i) N B := by
  constructor
  · rintro ⟨hn,hb,g,hg,hp,_⟩
    exact paired_types.mp ⟨hn,hb,g,hg,hp⟩
  · intro ht
    have h := all_paired_types.mpr ht
    exact ⟨h.1,h.2.1,realized_sum h⟩

end BBP.Pairs

#print axioms BBP.Pairs.complete_pairs
#print axioms BBP.Pairs.paired_classification
#print axioms BBP.Pairs.six_explicit
#print axioms BBP.Grid.two_lengths
#print axioms BBP.Grid.classes_independent
#print axioms BBP.Grid.bbp_diff
#print axioms BBP.Grid.bellard_diff
