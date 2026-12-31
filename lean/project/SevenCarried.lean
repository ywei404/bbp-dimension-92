import Coord

/-! # A block satisfying the two analytic tests
Positive offsets are extended by the signed ratio before imposing
the rational-coordinate certificate. -/
namespace BBP.Seven
open BBP.Transform BBP.Second

def Carried (N : ℕ) (B : ℚ) (x : ℂ) : Prop :=
  ∃ A : ℕ → ℚ, HasSum (term 1 B N A) 0 ∧ Cert (fun n => (pack B N A n:ℂ)) x

end BBP.Seven
