import AdmitDilog
import AdmitBridge

/-!
# The sum of the normalized Taylor coefficients

The disc identity applies before imposing rationality or any signed
shift. The radial correction in the angular formula is the dilated
series of the squared radius, multiplied by one half.
-/
noncomputable section
namespace BBP.Pairs
open Real BBP.Evaluations
set_option maxHeartbeats 2500000

private theorem polar_pt (β δ : ℝ) (hb : 0 < cos β) (hd : 0 < cos δ) :
    pt (tan δ) (tan β) = (radius β δ : ℂ) *
      Complex.exp ((theta β δ : ℂ) * Complex.I) := by
  have e : theta β δ + β = π/2 - δ := by unfold theta; ring
  have hc : sin δ = cos (theta β δ + β) := by rw [e,cos_pi_div_two_sub]
  have hs : cos δ = sin (theta β δ + β) := by rw [e,sin_pi_div_two_sub]
  rw [pt, div_eq_iff (pnz _)]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,
      tan_eq_sin_div_cos, radius]
  · rw [hc, cos_add]
    field_simp
  · field_simp
    rw [hs, sin_add]
    ring

private theorem polar_pow {z : ℂ} {r θ : ℝ}
    (he : z = (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)) (j : ℕ) :
    (z^j).re = r^j * cos (j*θ) := by
  rw [he,mul_pow,← Complex.exp_natCast_mul,
    show (j:ℂ) * ((θ:ℂ) * Complex.I) = ((j*θ:ℝ):ℂ) * Complex.I by push_cast; ring,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]

theorem insert_zeros {m : ℕ} {g f : ℕ → ℝ} {x : ℝ} (hm : 0 < m)
    (h : HasSum f x) (hv : ∀ n, g (m*n) = f n)
    (hz : ∀ n, ¬ m ∣ n → g n = 0) : HasSum g x := by
  have hi : Function.Injective (fun n : ℕ => m*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hm he
  have h0 : ∀ n, n ∉ Set.range (fun n : ℕ => m*n) → g n = 0 := by
    intro n hne
    exact hz n fun ⟨k,hk⟩ => hne ⟨k,hk.symm⟩
  apply (hi.hasSum_iff h0).mp
  exact h.congr_fun fun n => hv n

private theorem radial_sum {r : ℝ} {z : ℂ} (he : z = ((r^2:ℝ):ℂ)) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => r^j * (1+(-1:ℝ)^j) / (j:ℝ)^2) ((li2 z).re/2) := by
  refine insert_zeros (by decide : 0 < 2) ((li2_real_sum hz).div_const 2) ?_ ?_
  · intro n
    simp only [he, pow_mul, ← Complex.ofReal_pow,Complex.ofReal_re]
    push_cast
    ring
  · intro j hj
    have ho := Nat.odd_iff.mpr (by omega : j % 2 = 1)
    simp [ho.neg_one_pow]

theorem raw_sum {β δ : ℝ} (h : Domain β δ) :
    HasSum (fun j : ℕ => raw β δ j / (j:ℝ)^2) (π^2) := by
  have hb := h.1
  have hb' := h.2.1
  have hd := cos_delta_pos h
  have hc := cos_pos_of_mem_Ioo (show β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], hb'⟩)
  have ht : 0 < tan β := by
    rw [tan_eq_sin_div_cos]
    exact div_pos (sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])) hc
  have hk : 0 ≤ tan δ := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h.2.2.1 (by linarith [h.2.2.2,pi_pos])) hd.le
  have hkt : tan δ * tan β < 1 := by
    have hu := cos_pos_of_mem_Ioo (show δ+β ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [h.2.2.1,pi_pos],by linarith [h.2.2.2]⟩)
    rw [cos_add] at hu
    rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,div_mul_div_comm,
      div_lt_iff₀ (mul_pos hd hc),one_mul]
    linarith
  have hp := polar_pt β δ hc hd
  have hm := polar_pt β (-δ) hc (by rwa [cos_neg])
  rw [tan_neg, show radius β (-δ) = radius β δ by simp [radius],
    show theta β (-δ) = psi β δ by simp [theta,psi]] at hm
  have he : rad (tan δ) (tan β) = ((radius β δ ^ 2:ℝ):ℂ) := by
    rw [rad_cast, ← pnorm, hp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨ha,hc',hr,_⟩ := insidePair hk ht.le hkt
  have hh := paired _ _ hk ht hkt
  rw [arctan_tan (by linarith [pi_pos]) hb', Complex.add_re] at hh
  have hs := (((li2_real_sum ha).add (li2_real_sum hc')).sub (radial_sum he hr)).mul_left ((π/β)^2)
  rw [hh, ← mul_pow, div_mul_cancel₀ _ hb.ne'] at hs
  refine hs.congr_fun ?_
  intro j
  simp only [raw,polar_pow hp,polar_pow hm]
  ring

#print axioms raw_sum
end BBP.Pairs
end
