import SpectrumCoord
import LogGridMaps

/-! # Transport of both analytic tests by a common change of weights -/
noncomputable section
namespace BBP.Second.Transport
open BBP.Prime13 BBP.Prime13.Rank BBP.Coordinates BBP.Transform BBP.Grid Finset

set_option maxHeartbeats 880000
set_option maxRecDepth 4800

variable {N : ℕ} {A C : ℕ → ℚ} {ρ : ℝ} {z q : ℂ} {γ : RadAut} {B : ℚ}

theorem preserve_Z (hn : 0 < N) (hz : IsPrimitiveRoot z N) (hb : 1 < |B|)
    (ht : (ρ:ℂ)^N = (B:ℂ)⁻¹)
    (he : ∀ i : ℕ, rawWeight N C (ρ*z^i) = q*γ (rawWeight N A (ρ*z^i)))
    (h : HasSum (term 1 B N A) 0) : HasSum (term 1 B N C) 0 := by
  have hf := log_grid hn hz hb ht isAlgebraic_zero
    (show HasSum (term 1 B N A) ((0:ℝ)*Real.pi) by rwa [zero_mul]) γ
  simp only [Complex.ofReal_zero,zero_div,map_zero,zero_mul,neg_zero,mul_neg,
    sum_neg_distrib,neg_eq_zero] at hf
  rw [← Complex.hasSum_ofReal,Complex.ofReal_zero]
  have hs := raw_hasSum hn hb hz ht C
  rw [Fin.sum_univ_eq_sum_range (fun i => rawWeight N C (ρ*z^i) *
    Complex.log (1 - ρ*z^i)) N] at hs
  simp only [he,mul_assoc,←mul_sum,hf,mul_zero] at hs
  exact hs

theorem preserve_Z_iff (hn : 0 < N) (hz : IsPrimitiveRoot z N) (hb : 1 < |B|)
    (ht : (ρ:ℂ)^N = (B:ℂ)⁻¹) (hq : q ≠ 0)
    (he : ∀ i : ℕ, rawWeight N C (ρ*z^i) = q*γ (rawWeight N A (ρ*z^i))) :
    HasSum (term 1 B N A) 0 ↔ HasSum (term 1 B N C) 0 := by
  refine ⟨preserve_Z hn hz hb ht he, preserve_Z (q:=γ.symm (q⁻¹)) (γ:=γ.symm) hn hz hb ht ?_⟩
  intro i
  rw [he,←_root_.map_mul,inv_mul_cancel_left₀ hq,γ.symm_apply_apply]

private theorem real_target {A : ℕ → ℚ} {x : ℂ} (h : Cert (fun n => (A n:ℂ)) x) :
    (x.re:ℂ) = x := by
  have hm := h.sum.map Complex.imCLM Complex.imCLM.continuous
  have e : (x*(Real.pi:ℂ)^2).im = 0 := by
    apply HasSum.unique hm
    refine hasSum_zero.congr_fun ?_
    intro n
    change ((A n:ℂ)/(n:ℂ)^2).im = (0:ℝ)
    rw [show ((A n:ℂ)/(n:ℂ)^2) = (((A n:ℝ)/(n:ℝ)^2:ℝ):ℂ) by simp]
    exact Complex.ofReal_im _
  rw [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,
    zero_add] at e
  have e' := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ Real.pi_ne_zero)
  exact Complex.ext (by simp) (by simp [e'])

private theorem unpack (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (ht : (ρ:ℂ)^N = (B:ℂ)⁻¹) (h0 : (ρ:ℂ) ≠ 0) (A : ℕ → ℚ) (n : ℕ) (h : 0 < n) :
    (pack B N A n:ℂ) = ∑ i : Fin N, -rawWeight N A (ρ*z^i.val) * (ρ*z^i.val)^n := by
  rw [spectrum hn hz ht h0 (period_pack hn B A) n h]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  unfold rawWeight
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  simp [pack,Nat.div_eq_of_lt (show j-1 < N by omega),
    Nat.mod_eq_of_lt (show j-1 < N by omega),Nat.sub_add_cancel h1]

theorem preserve_C (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (ht : (ρ:ℂ)^N = (B:ℂ)⁻¹) (h0 : (ρ:ℂ) ≠ 0)
    (he : ∀ i : ℕ, rawWeight N C (ρ*z^i) = q*γ (rawWeight N A (ρ*z^i)))
    {x : ℝ} (hs : Cert (fun n => (pack B N A n:ℂ)) (x:ℂ)) :
    ∃ y : ℝ, Cert (fun n => (pack B N C n:ℂ)) (y:ℂ) := by
  let F : ℂ →ₗ[ℚ] ℂ := q • γ.toLinearMap
  have h : Cert (fun n => (pack B N C n:ℂ)) (F (x:ℂ)) := by
    apply (hs.transform (fun i : Fin N => ρ*z^i.val)
      (fun i => -rawWeight N A (ρ*z^i.val)) (unpack hn hz ht h0 A) F).congr
    intro n h
    rw [unpack hn hz ht h0 C _ h]
    refine sum_congr rfl fun i _ => ?_
    rw [he,map_neg]
    rfl
  exact ⟨(F (x:ℂ)).re,by rw [real_target h]; exact h⟩

#print axioms preserve_Z_iff
#print axioms preserve_C
end BBP.Second.Transport
end
