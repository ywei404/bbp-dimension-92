import CubicGaussian
import CubicFive

/-! # Two generators for the odd dilogarithmic values at radical order one -/
noncomputable section
namespace BBP.Bloch
open BBP.SmallKernel (val Zsq Zneg5 si ss3 ss4)
open BBP.LogGrid (odd3 odd32)

def J := Real.sqrt 3 * H

theorem si_value : oddValue si = -(1/5)*G := by
  have h₁ : val Zsq = Y := by apply Complex.ext <;> norm_num [val,Zsq,Y]
  have h₂ : val Zneg5 = W := by apply Complex.ext <;> norm_num [val,Zneg5,W]
  simp only [oddValue,si,contribution_im,h₁,h₂,dyadic_Y (@five),dyadic_W (@five),val_Z (@five)]
  push_cast
  ring

theorem ss3_value : oddValue ss3 = (1/3)*G := by
  simp only [oddValue,ss3,contribution_im,val_P (@five),val_R (@five)]
  push_cast
  linear_combination -1/2*κ_add

theorem ss4_value : oddValue ss4 = -(5/12)*J := by
  simp only [oddValue,ss4,contribution_rad,val_P (@five),val_R (@five),val_X (@five),J]
  push_cast
  linear_combination -1/2*Real.sqrt 3*κ_sub

theorem odd3_value : oddValue odd3 = (1/6)*J := by
  simp only [oddValue,odd3,contribution_rad,val_y1 (@five),val_y2 (@five),J]
  push_cast
  ring

theorem odd32_value : oddValue odd32 = -(5/12)*J := by
  simp only [oddValue,odd32,contribution_rad,val_q1 (@five),val_q2 (@five),J]
  push_cast
  linear_combination 1/2*Real.sqrt 3*κ_sub

end BBP.Bloch

namespace BBP.Second
open BBP.SmallKernel BBP.Transform BBP.LogGrid BBP.Bloch

theorem odd_span : ∃ G J : ℝ, ∀ P : Submodule ℚ ℝ, G ∈ P → J ∈ P →
    (∃ x ∈ P, HasSum (term 2 (-1024) 20 zi) x) ∧
    (∃ x ∈ P, HasSum (term 2 4096 24 extra3) x) ∧
    (∃ x ∈ P, HasSum (term 2 4096 24 extra4) x) ∧
    (∃ x ∈ P, HasSum (term 2 (3^12) 24 t3) x) ∧
    (∃ x ∈ P, HasSum (term 2 ((3/2)^12) 24 t32) x) := by
  refine ⟨G,J,fun P hG hJ => ⟨⟨_,?_,odd_zi⟩,⟨_,?_,odd_extra3⟩,⟨_,?_,odd_extra4⟩,
    ⟨_,?_,odd_t3⟩,⟨_,?_,odd_t32⟩⟩⟩
  · rw [si_value]
    simpa [Rat.smul_def] using P.smul_mem (-(1/5):ℚ) hG
  · rw [ss3_value]
    simpa [Rat.smul_def] using P.smul_mem (1/3:ℚ) hG
  · rw [ss4_value]
    simpa [Rat.smul_def] using P.smul_mem (-(5/12):ℚ) hJ
  · rw [odd3_value]
    simpa [Rat.smul_def] using P.smul_mem (1/6:ℚ) hJ
  rw [odd32_value]
  simpa [Rat.smul_def] using P.smul_mem (-(5/12):ℚ) hJ

#print axioms odd_span
end BBP.Second
end
