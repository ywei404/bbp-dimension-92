import AdmitBridge
import MixMain

/-! # The six paired types
The initial parameters are arbitrary real angles satisfying the geometric
and rationality conditions. The admissible mixtures are finite and their
positive integral dilation factors are unrestricted. -/
namespace BBP.Pairs
open BBP.Mix BBP.Transform

theorem all_paired_types {N : ℕ} {B : ℚ} :
    PairedRealized N B ↔ ∃ i : Row, Lifts (len i) (base i) N B :=
  (paired_realized_iff N B).trans paired_types

def PrimitivePair (N : ℕ) (B : ℚ) : Prop :=
  PairedRealized N B ∧ ¬ ∃ L D, PairedRealized L D ∧ L < N ∧ Lifts L D N B

theorem exactly_six {N : ℕ} {B : ℚ} :
    PrimitivePair N B ↔ ∃ i : Row, N = len i ∧ B = base i := by
  simp only [PrimitivePair,paired_realized_iff]
  exact primitive_types

#print axioms complete_pairs
#print axioms all_paired_types
#print axioms exactly_six
end BBP.Pairs
