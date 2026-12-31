import I180Defs

/-! The product in Section 18.2 by exponentiation and elimination of x³.
The proof leaves the branch of the imaginary part for the interval test. -/
noncomputable section
namespace BBP.I180
open BBP.Abel BBP.Angle BBP.Evaluations BBP.Evaluations.Cube BBP.Evaluations.Nine Complex
set_option maxHeartbeats 1200000

private lemma away {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hz
  simp at hz

private lemma plusNonzero {x : ℂ} (hn : ‖x‖ < 1) : 1+x ≠ 0 ∧ 1+x^2 ≠ 0 := by
  constructor
  · simpa only [sub_neg_eq_add] using away (z := -x) (by simpa using hn)
  · have hs : ‖-x^2‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
    simpa only [sub_neg_eq_add] using away hs

private lemma reducedProduct {x D E F : ℂ} (h : D*E^3 = 3*x/2)
    (hd : D ≠ 0) (he : E ≠ 0) (hf : F ≠ 0) :
    (2*x*D*F)^16 * (x*F^2)^20 / (D^52 * E^108 * F^56) = 2^52 / 3^36 := by
  apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
  calc
    _ = 2^16 * D^16 * F^56 * (3*x)^36 := by ring
    _ = _ := by
      rw [show 3*x = 2*(D*E^3) by linear_combination -2*h]
      ring

/-- Pair the two signs of i, without changing the cubic embedding. -/
theorem productG_pair {x : ℂ} (hx : x^3 = 1/2) :
    Complex.exp (BBP.Abel.G 1 x) =
      (1-2*x^2+x)^16 * (1+x+x^2/2)^20 / ((1-x)^52 * (1+x)^108 * (1+x^2)^56) := by
  have hn := insideX x hx
  have hp := small_pair hx small_a
  have hm := small_pair hx small_b
  obtain ⟨h₁,h₂⟩ := plusNonzero hn
  have hA : (1-(1+I)*x^2) * (1-(1-I)*x^2) = 1-2*x^2+x := by
    linear_combination -x^4*I_sq + 2*x*hx
  have hB : (1- (-(1+I)/2*x)) * (1- (-(1-I)/2*x)) = 1+x+x^2/2 := by
    linear_combination -x^2/4*I_sq
  have hG : G 1 x =
      ((16:ℕ):ℂ)*(log (1-(1+I)*x^2) + log (1-(1-I)*x^2)) +
      ((20:ℕ):ℂ)*(log (1- (-(1+I)/2*x)) + log (1- (-(1-I)/2*x))) -
      (((52:ℕ):ℂ)*log (1-x) + ((108:ℕ):ℂ)*log (1+x) + ((56:ℕ):ℂ)*log (1+x^2)) := by
    simp only [G, BBP.Abel.weighted, pow_one, sub_neg_eq_add]
    push_cast
    ring
  rw [hG, exp_sub]
  simp only [exp_add, exp_natCast_mul, exp_log (away hn), exp_log h₁, exp_log h₂,
    exp_log (away hp.1), exp_log (away hp.2), exp_log (away hm.1), exp_log (away hm.2), hA, hB]

/-- The three small polynomial identities suffice for the full product. -/
theorem productG {x : ℂ} (hx : x^3 = 1/2) :
    Complex.exp (BBP.Abel.G 1 x) = 2^52/3^36 := by
  have hn := insideX x hx
  obtain ⟨h₁,h₂⟩ := plusNonzero hn
  have hA : 1-2*x^2+x = 2*x*(1-x)*(1+x^2) := by
    linear_combination 2*(x-1)*hx
  have hB : 1+x+x^2/2 = x*(1+x^2)^2 := by
    linear_combination -(2+x^2)*hx
  have hC : (1-x)*(1+x)^3 = 3*x/2 := by
    linear_combination -(2+x)*hx
  rw [productG_pair hx, hA, hB]
  exact reducedProduct hC (away hn) h₁ h₂

#print axioms productG_pair
#print axioms productG

end BBP.I180
end
