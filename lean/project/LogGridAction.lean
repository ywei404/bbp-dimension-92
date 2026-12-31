import LogGridSigma

/-! # The rational-linear action on the antisymmetric spectrum -/
noncomputable section
namespace BBP.LogGrid
open Finset BBP.Analytic BBP.Prime13
open scoped ComplexConjugate
set_option maxHeartbeats 2900000
set_option maxRecDepth 16384

variable {h a N j : ℕ} {z : ℂ} {ρ : ℝ} {γ : RadAut} {A : ℕ → ℚ}

def twisted (ρ : ℝ) (γ : RadAut) : ℂ →ₗ[ℚ] ℂ where
  toFun x := (ρ:ℂ)⁻¹ * γ (ρ * (x-conj x))
  map_add' := by
    intro x y
    simp only [map_add,map_sub,mul_sub,mul_add,map_mul]
    ring
  map_smul' := by
    intro q x
    simp only [RingHom.id_apply,Rat.smul_def,map_mul,map_ratCast,map_sub]
    ring

theorem twisted_real (ρ x : ℝ) (γ : RadAut) : twisted ρ γ x = 0 := by
  change (ρ:ℂ)⁻¹ * γ (ρ * ((x:ℂ)-conj (x:ℂ))) = 0
  simp

private theorem reversed (hn : 0 < N) (hz : IsPrimitiveRoot z N) (r : ℕ) :
    (z^(N-r%N))⁻¹ = z^r := by
  rw [pow_sub₀ _ (hz.ne_zero hn.ne') (Nat.mod_lt _ hn).le,hz.pow_eq_one,
    one_mul,inv_inv,← reduceExponent hz r]

private theorem twisted_one (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hp : 0 < ρ) (hg : γ z = z^a)
    (hi : γ ((ρ:ℂ)⁻¹^(j-1)) = (sign h a j:ℂ) * (ρ:ℂ)⁻¹^(j-1))
    (hj : 1 ≤ j) (q : ℚ) (i : ℕ) :
    twisted ρ γ ((q:ℂ) * ((ρ:ℂ)*z^i)⁻¹^j) =
      (q:ℂ) * ((sign h a j:ℂ) * (ρ:ℂ)⁻¹^j) *
        ((z^(a*j))⁻¹^i - (z^(N-a*j%N))⁻¹^i) := by
  have hρ : (ρ:ℂ) * (ρ:ℂ)⁻¹^j = (ρ:ℂ)⁻¹^(j-1) := by
    have hx : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    conv_lhs => rw [← Nat.sub_add_cancel hj,pow_succ']
    exact mul_inv_cancel_left₀ hx _
  have h₁ : conj (z^i) = (z^i)⁻¹ := by rw [map_pow,conj_root hn hz,inv_pow]
  have h₂ : ρ * ((q:ℂ) * ((ρ:ℂ)*z^i)⁻¹^j - conj ((q:ℂ) * ((ρ:ℂ)*z^i)⁻¹^j)) =
      (q:ℂ)*(ρ:ℂ)⁻¹^(j-1)*((z^i)⁻¹^j - (z^i)^j) := by
    rw [map_mul,map_ratCast,map_pow,map_inv₀,map_mul,Complex.conj_ofReal,h₁,
      mul_inv,mul_inv,inv_inv,mul_pow,mul_pow,← hρ]
    ring
  have h₃ : ((z^a)^i)^j = (z^(a*j))^i := by
    rw [← pow_mul (z^a),Nat.mul_comm i j,pow_mul (z^a),pow_mul z a j]
  change (ρ:ℂ)⁻¹ * γ _ = _
  rw [h₂,map_mul,map_mul,map_ratCast,hi,map_sub,map_pow,map_inv₀,map_pow,hg,
    map_pow γ (z^i),map_pow,hg,inv_pow ((z^a)^i),h₃,← inv_pow (z^(a*j)),reversed hn hz,← hρ]
  have hx : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

theorem twisted_weight (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hp : 0 < ρ) (hg : γ z = z^a)
    (hi : ∀ j : ℕ, (j:ZMod h) = 1 →
      γ ((ρ:ℂ)⁻¹^(j-1)) = (sign h a j:ℂ) * (ρ:ℂ)⁻¹^(j-1))
    (hr : OnResidue h N 1 A) (i : ℕ) :
    twisted ρ γ (-rawWeight N A (ρ*z^i)) =
      ∑ j ∈ Icc 1 N, ((A j:ℂ)/N) * ((sign h a j:ℂ) * (ρ:ℂ)⁻¹^j) *
        ((z^(a*j))⁻¹^i - (z^(N-a*j%N))⁻¹^i) := by
  rw [rawWeight,← sum_neg_distrib,map_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  by_cases ha : A j = 0
  · simp [ha]
  rw [← neg_mul,← Rat.cast_neg,neg_neg,
    twisted_one hn hz hp hg (hi j (hr j h₁ h₂ ha)) h₁,Rat.cast_div,Rat.cast_natCast]

#print axioms twisted_weight
end BBP.LogGrid
end
