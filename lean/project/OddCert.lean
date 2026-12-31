import SpectrumCoord

/-! A purely imaginary Fourier row cannot contribute a real multiplier
under the rational-coordinate test. This works on a signed period. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Prime13 BBP.Grid Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1900000
set_option maxRecDepth 16384

variable {N : ℕ} {c B : ℚ} {A : ℕ → ℚ} {x : ℝ}

theorem conjeq (hn : 0 < N) (hc : 1 < c) (hb : 1 < |B|) (he : B^2 = c^N)
    {z : ℂ} (hz : z^N = (B:ℂ)⁻¹) : conj (z⁻¹) = (c:ℂ)*z := by
  have hb0 : (B:ℂ) ≠ 0 := by
    exact_mod_cast (show B ≠ 0 from fun h => by norm_num [h] at hb)
  have hz0 : z ≠ 0 := fun h => inv_ne_zero hb0 (by rw [← hz,h,zero_pow hn.ne'])
  have h0 : 0 < (c:ℝ) := by exact_mod_cast (zero_lt_one.trans hc)
  have ht : (c:ℝ)*‖z‖^2 = 1 := by
    apply (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').mp
    rw [mul_pow,← pow_mul,Nat.mul_comm 2 N,pow_mul,← norm_pow,hz,norm_inv,
      ← Rat.cast_pow,← he,Rat.cast_pow,Complex.norm_ratCast,inv_pow]
    rw [sq_abs]
    have hn' : (B:ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 from fun h => by norm_num [h] at hb)
    exact mul_inv_cancel₀ (pow_ne_zero _ hn')
  rw [map_inv₀]
  apply inv_eq_of_mul_eq_one_right
  rw [show conj z * (↑c*z) = ↑c * (z*conj z) by ring,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_ratCast,← Complex.ofReal_mul,ht,Complex.ofReal_one]

theorem odd_weight (hn : 0 < N) (hc : 1 < c) (hb : 1 < |B|) (he : B^2 = c^N)
    (hz : A N = 0) (ho : ∀ j : ℕ, 0 < j → j < N → A j * c^j + B * A (N-j) = 0)
    {z : ℂ} (ht : z^N = (B:ℂ)⁻¹) : conj (rawWeight N A z) = -rawWeight N A z := by
  have hb0 : (B:ℂ) ≠ 0 := by
    exact_mod_cast (show B ≠ 0 from fun h => by norm_num [h] at hb)
  have hz0 : z ≠ 0 := fun h => inv_ne_zero hb0 (by rw [← ht,h,zero_pow hn.ne'])
  have hw : rawWeight N A z =
      ∑ j ∈ Ico 1 N, ((-(A j / (N:ℚ)):ℚ):ℂ)*z⁻¹^j := by
    rw [rawWeight,show Icc 1 N = insert N (Ico 1 N) by ext i; simp; omega,Finset.sum_insert (by simp)]
    simp [hz]
  rw [hw,map_sum,← sum_neg_distrib]
  refine sum_bij (fun j _ => N-j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Ico] at *
    omega
  · intro i hi j hj h
    simp only [mem_Ico] at *
    omega
  · intro j hj
    simp only [mem_Ico] at *
    exact ⟨N-j,by omega,by omega⟩
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have h0 : (A j:ℂ)*(c:ℂ)^j+(B:ℂ)*A (N-j) = 0 := by exact_mod_cast ho j h1 h2
  have hi : z⁻¹^(N-j) = (B:ℂ)*z^j := by
    rw [inv_pow,pow_sub₀ _ hz0 h2.le,ht,mul_inv,inv_inv,inv_inv]
  rw [map_mul,map_ratCast,map_pow,conjeq hn hc hb he ht,hi,mul_pow]
  push_cast
  linear_combination -(z^j / (N:ℂ)) * h0

theorem odd_zero (hn : 0 < N) (hc : 1 < c) (hb : 1 < |B|) (he : B^2 = c^N)
    (hz : A N = 0) (ho : ∀ j : ℕ, 0 < j → j < N → A j * c^j + B * A (N-j) = 0)
    (hs : Cert (fun n => (pack B N A n:ℂ)) (x:ℂ)) : x = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have hr : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hn.ne'
  have ht0 := (grid_inside hn hb hr ht).1
  let a (i : Fin N) := t*z^i.val
  let w (i : Fin N) := -rawWeight N A (a i)
  have rep (n : ℕ) (h : 0 < n) : (pack B N A n:ℂ) = ∑ i, w i*a i^n := by
    rw [spectrum hn hr ht ht0 (period_pack hn B A) n h]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [a,w]
    congr 2
    unfold rawWeight
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    simp [pack,Nat.div_eq_of_lt (show j-1 < N by omega),
      Nat.mod_eq_of_lt (show j-1 < N by omega),Nat.sub_add_cancel h1]
  let F := (Complex.conjAe.restrictScalars ℚ).toLinearMap
  have hf (y : ℂ) : F y = conj y := rfl
  have fw (i : Fin N) : F (w i) = -w i := by
    rw [hf]
    unfold w
    rw [map_neg,odd_weight hn hc hb he hz ho]
    unfold a
    rw [mul_pow,ht,← pow_mul,Nat.mul_comm i.val N,pow_mul,hr.pow_eq_one,one_pow,mul_one]
  have h := hs.test a w rep F
  have ht' := hs.test a w rep LinearMap.id
  have hx := h.unique (ht'.neg.congr_fun (by
    intro n
    simp [fw,neg_mul,neg_div]))
  rw [hf,Complex.conj_ofReal,LinearMap.id_apply,← neg_mul] at hx
  have e := mul_right_cancel₀ (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero :
    (Real.pi:ℂ)^2 ≠ 0) hx
  rw [← Complex.ofReal_neg] at e
  linarith [Complex.ofReal_injective e]

#print axioms odd_zero
end BBP.Second
end

