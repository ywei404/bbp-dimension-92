import CubicBloch

/-! # Interior transformations for Bloch--Wigner values -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex
open scoped ComplexConjugate
set_option maxHeartbeats 550000

theorem reflect (z : ℂ) (hz : ‖z‖ < 1) (hw : ‖1-z‖ < 1) :
    D (1-z) = -D z := by
  have h := congrArg Complex.im (reflectionDisc z hz hw)
  have hl : (li2 (1/2)).im = 0 := by
    have hl := li2_conj (z:=1/2) (by norm_num)
    have he := congrArg Complex.im hl
    simp only [map_div₀,map_one,map_ofNat,conj_im] at he
    linarith
  have hr : (log (1/2)).im = 0 := by
    rw [← ofReal_ofNat,← ofReal_one,← ofReal_div,← ofReal_log (by norm_num),ofReal_im]
  simp only [add_im,sub_im,pow_two,mul_im,hr,hl,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,log_re] at h
  unfold D R
  rw [sub_sub_cancel]
  linarith

theorem landen (z : ℂ) (hz : ‖z‖ < 1) (hn : z ≠ 0) (hw : ‖-z/(1-z)‖ < 1) :
    D (-z/(1-z)) = -D z := by
  have h₀ := right hz.le (by intro h; rw [h,norm_one] at hz; linarith)
  have h₁ := right (z:=-z) (by simpa using hz.le)
    (by
      intro h
      have hh : ‖-z‖ < 1 := by simpa using hz
      rw [h,norm_one] at hh
      linarith)
  have hz₁ : 1-z ≠ 0 := by intro h; simp [h] at h₀
  have hz₂ : 1- -z ≠ 0 := by intro h; simp [h] at h₁
  have hmul : 1-(-z)*(-z) = (1- -z)*(1-z) := by ring
  have hr : (1- -z)/(1-(-z)*(-z)) = (1-z)⁻¹ := by
    rw [hmul]
    field_simp
  have hp : -z*(1- -z)/(1-(-z)*(-z)) = -z/(1-z) := by
    rw [mul_div_assoc,hr,div_eq_mul_inv]
  have hh := abelDisc (-z) (-z) (by simpa using hz) (by simpa using hz)
    (by rw [hp]; exact hw) (by rw [hp]; exact hw)
  have hlog : log ((1-z)⁻¹) = -log (1-z) := by
    have hi : 0 < ((1-z)⁻¹).re := by rw [inv_re]; exact div_pos h₀ (normSq_pos.mpr hz₁)
    have he := BBP.Zero.combine hi h₀
    rw [inv_mul_cancel₀ hz₁,log_one] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [hp,hr,show (-z)*(-z) = z^2 by ring, hlog,
    show li2 (z^2) = 2*(li2 z + li2 (-z)) by linear_combination -2*li2_dup hz] at hh
  have h := congrArg Complex.im hh
  simp only [sub_im,add_im,neg_re,neg_im,mul_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,log_re] at h
  have hdiv : R (-z/(1-z)) = R (-z) - R (1-z) := by
    rw [R,R,R,norm_div,Real.log_div (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hn)) (norm_ne_zero_iff.mpr hz₁)]
  rw [D,D,hdiv,show R (-z)=R z by rw [R,R,norm_neg],
    show 1- -z/(1-z)=(1-z)⁻¹ by field_simp; ring,hlog,neg_im]
  unfold R
  linarith

#print axioms landen
#print axioms reflect
end BBP.Bloch
end
