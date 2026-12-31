import KernelArray

/-! # The dimension of the admissible grid of length 120

Use the height-one support sieve and the modular test on the input
coefficients. At a zero logarithm, translate by the known R2 block to
apply the nonzero support theorem and subtract its image. -/

noncomputable section
namespace BBP.SmallKernel
open Module Polynomial Finset BBP.Transform BBP.Prime13 BBP.Prime13.Small.Orbit
open BBP.Upper BBP.Upper.Endpoint

set_option maxHeartbeats 430000
set_option maxRecDepth 16384

private def inflate (Q : ℚ[X]) : (Fin 24 → ℚ) →ₗ[ℚ] (Fin 120 → ℚ) where
  toFun x i := -(120:ℚ) * (Q * vector x).coeff i.val
  map_add' := by
    intro x y
    funext i
    simp only [vector_add,mul_add,coeff_add,Pi.add_apply]
  map_smul' := by
    intro q x
    funext i
    simp only [vector_smul,mul_left_comm Q,coeff_C_mul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

private def weights (A : ℕ → ℚ) (j : ℕ) := -(A (j+1) / 120)

private theorem packet_array (A : ℕ → ℚ) :
    arr (packet (2*60) 1 (weights A)) = arr A := by
  funext i
  unfold arr array packet
  rw [sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
  · simp only [Rank.apart,one_mul,Nat.add_comm 1 i.val,ite_true,weights]
    norm_num
    ring
  intro k _ hk
  exact ite_eq_right (by unfold Rank.apart; omega)

private theorem logs_of_H (E h : ℕ) (ρ : ℝ) (ζ : ℂ) (v : ℕ → ℚ) :
    logs E h ρ ζ (H (2*E) v).coeff = logs E h ρ ζ v := by
  rw [logs,logs]
  refine sum_congr rfl ?_
  intro i _
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  rw [coeff_H _ _ (mem_range.mp hk)]

variable {S : List Label}

private theorem in_model (grid_mem : (⟨1,60,24,S⟩ : Small.Orbit.Grid) ∈ support21) {Q : ℚ[X]} {ρ : ℝ} {ζ : ℂ}
    (hQ : X^(2*60) - C (((2:ℚ)/1)^60) = G S * Q)
    (hz : IsPrimitiveRoot ζ (2*60*1)) (hρ : ((ρ:ℂ)⁻¹)^(2*1) = (((2:ℚ)/1:ℚ):ℂ))
    {a : Fin 120 → ℚ} (ha : a ∈ admissible) (hn : value (2^60) 120 a ≠ 0) :
    a ∈ (piAlg.comap (model 60 1 24 ρ ζ Q)).map (inflate Q) := by
  let v := weights (extend a)
  let x := value (2^60) 120 a
  have hx : IsAlgebraic ℚ x := ha
  have hb : 1 < |(2:ℚ)^60| := by norm_num
  have hs : HasSum (term 1 (2^60) (2*60*1) (packet (2*60) 1 v)) (x*Real.pi) := by
    apply (value_iff hb).mp
    change value _ 120 (arr (packet (2*60) 1 (weights (extend a)))) = x
    rw [packet_array,arr,array_extend]
  have ht : (ρ:ℂ)^(2*60*1) = (((2:ℚ)^60:ℚ):ℂ)⁻¹ := by
    rw [Rat.cast_pow,show ((2:ℚ):ℂ) = (((2:ℚ)/1:ℚ):ℂ) by rw [div_one],← hρ,← pow_mul,
        inv_pow,inv_inv]
  have hρ0 := (grid_inside (by decide) hb hz ht).1
  have hlog : logs 60 1 ρ ζ v = ((ρ:ℂ) * (x:ℂ)) * Real.pi := by
    have h := (Complex.hasSum_ofReal.mpr hs).unique (raw_hasSum (by decide) hb hz ht _)
    rw [packet_logs (by decide) (by decide),Complex.ofReal_mul] at h
    rw [mul_assoc,h,mul_inv_cancel_left₀ hρ0]
  have hw : logs 60 1 ρ ζ v ∈ piAlg := by
    refine ⟨_,?_,hlog⟩
    have h := (rad_alg (by decide) hρ).inv
    rw [inv_inv] at h
    exact h.mul (RadicalSlice.coe_alg.mpr hx)
  have hw0 : logs 60 1 ρ ζ v ≠ 0 := by
    rw [hlog]
    exact mul_ne_zero (mul_ne_zero hρ0 (Complex.ofReal_ne_zero.mpr hn))
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ht' := List.all_eq_true.mp supportOK21 _ grid_mem
  rw [Small.Orbit.Grid.valid,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨hh,he,heven,hd,hw'⟩,ht'⟩ := ht'
  obtain ⟨W,hW,hW'⟩ := bounded_quotient (Or.inl ⟨rfl,rfl⟩ : Small.Listed 2 1)
    hh he heven hd hw' hz hρ hw hw0 libOK21 ht'
  have heq := cancel_quotient (by decide) hQ hW'
  refine ⟨fun i : Fin 24 => W.coeff i.val,?_,?_⟩
  · change logs 60 1 ρ ζ (Q * vector (fun i : Fin 24 => W.coeff i.val)).coeff ∈ piAlg
    rw [vector_of_poly hW,← heq,logs_of_H]
    exact hw
  · funext i
    change -(120:ℚ) * (Q * vector (fun i : Fin 24 => W.coeff i.val)).coeff i.val = a i
    rw [vector_of_poly hW,← heq]
    change -(120:ℚ) * (H 120 v).coeff i.val = a i
    rw [coeff_H _ _ i.isLt]
    unfold v weights
    rw [extend_at]
    ring

theorem dim_via_model (grid_mem : (⟨1,60,24,S⟩ : Small.Orbit.Grid) ∈ support21) {Q : ℚ[X]} {ρ : ℝ} {ζ : ℂ}
    (hQ : X^(2*60) - C (((2:ℚ)/1)^60) = G S * Q)
    (hz : IsPrimitiveRoot ζ (2*60*1)) (hρ : ((ρ:ℂ)⁻¹)^(2*1) = (((2:ℚ)/1:ℚ):ℂ))
    (hm : finrank ℚ (piAlg.comap (model 60 1 24 ρ ζ Q)) + 11 ≤ 24) :
    finrank ℚ admissible ≤ 13 := by
  let W := piAlg.comap (model 60 1 24 ρ ζ Q)
  suffices h : admissible ≤ W.map (inflate Q) from
    (Submodule.finrank_mono h).trans ((Submodule.finrank_map_le _ _).trans (by unfold W; omega))
  intro a ha
  by_cases h : value (2^60) 120 a = 0
  · let b := arr (pack (-4) 4 (BBP.Formal94.num 1))
    have hb : value (2^60) 120 b = 1 := ref_value
    have hb' : b ∈ admissible := by
      change IsAlgebraic ℚ (value (2^60) 120 b)
      rw [hb]
      exact isAlgebraic_one
    have hab := in_model grid_mem hQ hz hρ (admissible.add_mem ha hb') (by rw [map_add,h,hb]; norm_num)
    have hb'' := in_model grid_mem hQ hz hρ hb' (by rw [hb]; norm_num)
    have hh := (W.map (inflate Q)).sub_mem hab hb''
    rw [add_sub_cancel_right] at hh
    exact hh
  exact in_model grid_mem hQ hz hρ ha h


#print axioms dim_via_model
end BBP.SmallKernel
end
