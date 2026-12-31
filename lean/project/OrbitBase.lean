import Mathlib

/-! The pointwise form of the finite linear period condition of Section 22.
The algebraic coefficients act on the comparison functions. No assumption
of independence of those functions is made. -/
namespace BBP.Period

def LinearPeriod {N : ℕ} {X : Type} (P : X) (D : Fin N → X → ℂ) (t : X → ℂ) : Prop :=
  ∀ (w : Fin N → ℂ) (c : ℂ), (∀ j, IsAlgebraic ℚ (w j)) → IsAlgebraic ℚ c →
    (∑ j, w j * D j P) + c * t P ^ 2 = 0 →
    ∀ Q : X, (∑ j, w j * D j Q) + c * t Q ^ 2 = 0

end BBP.Period

