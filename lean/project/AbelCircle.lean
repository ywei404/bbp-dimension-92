import AbelDefs

/-! On the unit circle the two formulas for F agree by the Fourier
expansion of the second Bernoulli polynomial. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations BBP.Bloch
open scoped Real
set_option maxHeartbeats 1200000

theorem exp_ratio {z : ℂ} (hz : z ≠ 0) (ho : 1-z ≠ 0) :
    exp (log (1-z)-log (1-1/z)) = -z := by
  have hw : 1-1/z ≠ 0 := by
    intro e
    have h := (div_eq_iff hz).mp (sub_eq_zero.mp e).symm
    rw [one_mul] at h
    exact ho (sub_eq_zero.mpr h)
  rw [exp_sub, exp_log ho,exp_log hw,div_eq_iff hw]
  field_simp
  ring

private theorem Fourier {z : ℂ} (hz : ‖z‖ = 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : exp (2*(π:ℂ)*x*I) = z) :
    li2 z + li2 (1/z) = 2*(π:ℂ)^2*((x:ℂ)^2-x+6⁻¹) := by
  have hw : ‖1/z‖ ≤ 1 := by simp [hz]
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero hx
  have hb := bernoulliFun_two x
  unfold bernoulliFun at hb
  norm_num [hb, Nat.factorial] at h
  have hh := (Complex.hasSum_ofReal.mpr h).mul_left (2:ℂ)
  have hv := (closed_sum hz.le).add (closed_sum hw)
  convert hv.unique (hh.congr_fun ?_) using 1
  · push_cast
    ring
  intro n
  have hpow : exp (↑(2*π*(n:ℝ)*x) * I) = z ^ n := by
    rw [← he,← exp_natCast_mul]
    push_cast
    congr 1
    ring
  have hneg : exp (-(↑(2*π*(n:ℝ)*x) * I)) = (1/z) ^ n := by
    rw [exp_neg,hpow,one_div,inv_pow]
  rw [ofReal_mul, ofReal_cos, cos, hpow, neg_mul, hneg]
  push_cast
  ring

theorem circle {z : ℂ} (hz : ‖z‖ = 1) (ho : 1-z ≠ 0) :
    li2 z + li2 (1/z) = -(π:ℂ)^2/6 - (log (1-z)-log (1-1/z))^2/2 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hw : ‖1/z‖ = 1 := by simp [hz]
  have ho' : 1/z ≠ 1 := by
    intro h
    rw [div_eq_iff hn,one_mul] at h
    exact ho (sub_eq_zero.mpr h)
  have h1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (BBP.Bloch.right hz.le (sub_ne_zero.mp ho).symm)))
  have h2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (BBP.Bloch.right hw.le ho')))
  let L := log (1-z)-log (1-1/z)
  have hE : exp L = -z := exp_ratio hn ho
  have hL : L.re = 0 := by
    apply Real.exp_injective
    rw [← norm_exp, hE, norm_neg,hz,Real.exp_zero]
  have him : ↑L.im * I = L := by simpa [hL] using re_add_im L
  let x := (L.im + π)/(2*π)
  have hx : x ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [x,L]
    rw [log_im,log_im]
    constructor
    · exact div_nonneg (by linarith [h1.1,h2.2]) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 2*π)]
    linarith [h1.2,h2.1]
  have e : 2*π*x = L.im+π := by
    unfold x
    have := Real.pi_pos
    field_simp
  have ec : 2*(π:ℂ)*x*I = L + π*I := by
    rw [← ofReal_ofNat,← ofReal_mul,← ofReal_mul,e,ofReal_add,add_mul,him]
  rw [Fourier hz hx (by rw [ec,exp_add,hE,exp_pi_mul_I];ring)]
  change _ = -(π:ℂ)^2/6 - L^2/2
  rw [show L = (2*(π:ℂ)*x-π)*I by linear_combination -ec, mul_pow, I_sq]
  ring

#print axioms circle
end BBP.Abel
end
