import SevenProfile
import SevenWeights

/-! # Injective linear transport from any primitive residue to residue one
The linear map is defined on the ambient rational arrays, by extending
the inverse of the Fourier transform from its image. Its restriction to
the indicated residue is injective, and the logarithmic test is preserved
in both directions. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Prime13.Rank BBP.SmallKernel BBP.Transform BBP.Coordinates
open Finset
open private BBP.LogGrid.rawMap BBP.LogGrid.rawMap_inj from LogGridMaps

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem map_at (N : ℕ) (ρ : ℝ) (z : ℂ) (γ : RadAut) (A : ℕ → ℚ) (i : ℕ) :
    BBP.LogGrid.rawMap N ρ z γ (array N A) i = γ (rawWeight N A (ρ*z^i)) := by
  change γ (rawWeight N (extend (array N A)) (ρ*z^i)) = _
  apply congrArg γ
  rw [rawWeight,rawWeight]
  refine sum_congr rfl fun j hj => ?_
  rw [extend_array hj]

private theorem radial_data {h : ℕ} (hh : 0 < h) :
    ∃ ρ : ℝ, (ρ:ℂ) ≠ 0 ∧ (ρ:ℂ)⁻¹^(2*h) = ((2:ℚ):ℂ) ∧
      (ρ:ℂ)^(120*h) = (((2:ℚ)^60:ℚ):ℂ)⁻¹ := by
  let u := (2:ℝ)^(((2*h:ℕ):ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have he : u^(2*h) = (2:ℝ) := by
    unfold u
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  refine ⟨u⁻¹,by exact_mod_cast (inv_ne_zero hu.ne'),?_,?_⟩
  · rw [Complex.ofReal_inv,inv_inv,← Complex.ofReal_pow,he]
    norm_num
  · rw [show 120*h = 2*h*60 by ring,Complex.ofReal_inv,inv_pow,pow_mul,
      ← Complex.ofReal_pow,he]
    norm_num

theorem move_family {h r : ℕ} (hh : 0 < h) (hr : r.Coprime h) :
    ∃ T : (Fin (120*h) → ℚ) →ₗ[ℚ] (Fin (120*h) → ℚ),
      (∀ A C : ℕ → ℚ, OnResidue h (120*h) r A → OnResidue h (120*h) r C →
        T (array (120*h) A) = T (array (120*h) C) → array (120*h) A = array (120*h) C) ∧
      ∀ A : ℕ → ℚ, OnResidue h (120*h) r A →
        ∃ C : ℕ → ℚ, T (array (120*h) A) = array (120*h) C ∧
          OnResidue h (120*h) 1 C ∧
          (HasSum (term 1 (2^60) (120*h) A) 0 ↔ HasSum (term 1 (2^60) (120*h) C) 0) ∧
          ∀ x : ℝ, Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ) →
            ∃ y : ℝ, Cert (fun n => (pack (2^60) (120*h) C n:ℂ)) (y:ℂ) := by
  let N := 120*h
  have hn : 0 < N := by unfold N; positivity
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have hz : IsPrimitiveRoot z (120*h) := Complex.isPrimitiveRoot_exp _ hn.ne'
  obtain ⟨ρ,h0,hρ,ht⟩ := radial_data hh
  obtain ⟨γ,q,hq,hrow⟩ := Transport.simultaneous hh hr hz hρ
  let idγ : RadAut := AlgEquiv.refl
  let G := BBP.LogGrid.rawMap N ρ z idγ
  let F := q • BBP.LogGrid.rawMap N ρ z γ
  have hG : Function.Injective G := BBP.LogGrid.rawMap_inj hn hz h0 idγ
  have hF : Function.Injective F := by
    intro a c he
    apply BBP.LogGrid.rawMap_inj hn hz h0 γ
    funext i
    exact mul_left_cancel₀ hq (congrFun he i)
  obtain ⟨H,hH⟩ := G.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hG)
  let T := H.comp F
  have moved (A : ℕ → ℚ) (ha : OnResidue h N r A) :
      ∃ C : ℕ → ℚ, T (array N A) = array N C ∧ OnResidue h N 1 C ∧
        G (array N C) = F (array N A) ∧
        ∀ i : ℕ, rawWeight N C (ρ*z^i) = q*γ (rawWeight N A (ρ*z^i)) := by
    obtain ⟨C,hc,he⟩ := hrow A ha
    have hgf : G (array N C) = F (array N A) := by
      funext i
      change BBP.LogGrid.rawMap N ρ z idγ (array N C) i =
        q*BBP.LogGrid.rawMap N ρ z γ (array N A) i
      rw [map_at,map_at]
      exact he i
    refine ⟨C,?_,hc,hgf,he⟩
    change H (F (array N A)) = _
    rw [←hgf]
    exact LinearMap.congr_fun hH _
  refine ⟨T,?_,?_⟩
  · intro A C ha hc he
    obtain ⟨U,hu,_,hgu,_⟩ := moved A ha
    obtain ⟨V,hv,_,hgv,_⟩ := moved C hc
    apply hF
    rw [←hgu,←hgv,←hu,←hv]
    exact congrArg G he
  · intro A ha
    obtain ⟨C,hc,hrc,_,he⟩ := moved A ha
    exact ⟨C,hc,hrc,Transport.preserve_Z_iff hn hz (by norm_num) ht hq he,
      fun _ => Transport.preserve_C hn hz ht h0 he⟩

#print axioms move_family
end BBP.Second
end
