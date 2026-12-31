import CubicDisc
import Mathlib.NumberTheory.ZetaValues

/-! The lifted dilogarithm modulo the period of Section 17. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations
open scoped Real

abbrev Q := ℂ ⧸ AddSubgroup.zmultiples ((π:ℂ)^2/24)
def q : ℂ →+ Q := QuotientAddGroup.mk' _
def T : ℂ := (π:ℂ)*I/2

/-- A logarithmic splitting on the subgroup used in the calculation. -/
structure Logs where
  G : ℂ → Prop
  s : ℂ → ℂ
  neg_one : G (-1)
  ne : ∀ {z}, G z → z ≠ 0
  mul : ∀ {x y}, G x → G y → G (x*y)
  div : ∀ {x y}, G x → G y → G (x/y)
  add : ∀ {x y}, G x → G y → s (x*y) = s x+s y
  lifting : ∀ {z}, G z → ∃ n : ℤ, log z - s z = (n:ℂ)*T

/-- The principal branch, with an inversion convention on the outer region. -/
def F (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then li2 z
  else -li2 (1/z) - (π:ℂ)^2/6 - (log (1-z)-log (1-1/z))^2/2

def R (L : Logs) (z : ℂ) : Q :=
  q (F z + L.s z * log (1-z) - L.s z * L.s (1-z)/2)

theorem Logs.one (L : Logs) : L.G 1 := by
  simpa using L.mul L.neg_one L.neg_one

theorem Logs.unit (L : Logs) : L.s 1 = 0 := by
  simpa using (L.add L.one L.one).symm

theorem Logs.neg (L : Logs) : L.s (-1) = 0 := by
  have h := L.add L.neg_one L.neg_one
  rw [neg_one_mul,neg_neg,L.unit] at h
  linear_combination -h/2

theorem Logs.sub (L : Logs) {a b : ℂ} (ha : L.G a) (hb : L.G b) :
    L.s (a/b) = L.s a - L.s b := by
  have h := L.add (L.div ha hb) hb
  rw [div_mul_cancel₀ _ (L.ne hb)] at h
  exact eq_sub_of_add_eq h.symm

theorem Logs.sign (L : Logs) {a : ℂ} (ha : L.G a) : L.s (-a) = L.s a := by
  simpa [L.neg] using L.add L.neg_one ha

end BBP.Abel
end
