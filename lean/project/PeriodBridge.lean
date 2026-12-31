import PeriodMatrix

/-! Extracting both relations from a single numerical period identity. -/
noncomputable section
namespace BBP.Period
open scoped ComplexConjugate
open Finset
variable {N : ℕ} {X : Type} {l d b : Fin N → ℂ}
set_option maxHeartbeats 950000

theorem linear_coeff {v w : Fin N → ℂ} {c k : ℂ} (hk : k ≠ 0)
    (h : ∀ a : ℂ, a ≠ 0 →
      (∑ j, w j * (d j + a*l j*k + a^2*v j)) + c * tau ^ 2 = 0) :
    ∑ j, w j * l j = 0 := by
  have hp := h 1 one_ne_zero
  have hm := h (-1) (by norm_num)
  have he : (2*k)*(∑ j, w j * l j) =
      (∑ j, w j * (d j + 1*l j*k + (1:ℂ)^2*v j)) -
      (∑ j, w j * (d j + (-1)*l j*k + (-1:ℂ)^2*v j)) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  refine (mul_eq_zero.mp (he.trans ?_)).resolve_left (mul_ne_zero two_ne_zero hk)
  linear_combination hp - hm

namespace Frame
variable (f : Frame X l d b) {w : Fin N → ℂ} {x : ℂ}

/-- The zero relation in the coordinate functions. -/
def Vanishes (f : Frame X l d b) (w : Fin N → ℂ) (x : ℂ) :=
  ∀ Q, (∑ j, w j * corner f.M j Q) + (x/4) * f.t Q ^ 2 = 0

theorem vanishes (hL : f.L) (hw : ∀ j, IsAlgebraic ℚ (w j)) (hx : IsAlgebraic ℚ x)
    (h : (∑ j, w j * d j) = x * (Real.pi:ℂ)^2) : f.Vanishes w x := by
  have h4 : IsAlgebraic ℚ (4:ℂ) := by
    have hi : IsIntegral ℚ (algebraMap ℚ ℂ 4) := isIntegral_algebraMap
    simpa using hi.isAlgebraic
  apply hL w (x/4) hw (by rw [div_eq_mul_inv]; exact hx.mul h4.inv)
  simp only [f.corner_at,f.tate,tau_sq,h]
  ring

theorem coordinate_part (hv : f.Vanishes w x) (F : ℂ →ₗ[ℚ] ℂ) :
    ∑ j, F (w j)*d j = F x*(Real.pi:ℂ)^2 := by
  have h := f.rational.descent hv F f.P
  have hF : F (x/4) = F x/4 := by
    have he (u : ℂ) : u/4 = (1/4:ℚ) • u := by rw [Rat.smul_def]; push_cast; ring
    rw [he,he (F x),map_smul]
  simp only [f.corner_at,f.tate,tau_sq,hF] at h
  linear_combination h

theorem logarithmic_part (hv : f.Vanishes w x) {k : ℂ} (hk : k ≠ 0)
    (hb : ∀ j, -b j-conj (b j) = k) : ∑ j, w j * l j = 0 := by
  obtain ⟨v,hv'⟩ := f.variation
  refine linear_coeff (d:=d) (v:=v) (c:=x/4) hk ?_
  intro a ha
  obtain ⟨Q,ht,hQ⟩ := hv' a ha
  simpa only [ht,hQ,hb] using hv Q

#print axioms vanishes
#print axioms coordinate_part
#print axioms logarithmic_part
end Frame
end BBP.Period
end

