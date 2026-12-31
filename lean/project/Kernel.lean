import KernelSpan
import KernelRestrict

/-! # Exact rational kernels of the BBP and Bellard evaluations

All coefficients are one-based, with the outer prefactor included.
Entries beyond the displayed length are immaterial. -/

noncomputable section
namespace BBP.SmallKernel
open BBP.Transform Module
set_option maxHeartbeats 650000
set_option maxRecDepth 16384

theorem zero8_iff (A : ℕ → ℚ) :
    HasSum (term 1 16 8 A) 0 ↔ ∃ a : ℚ, array 8 A = a • array 8 z8 := by
  constructor
  · intro hs
    obtain ⟨c,hc⟩ := zero_representation (pack_zero (k:=15) (D:=16) (N:=8) (A:=A)
      (by decide) (by decide) (by norm_num) rfl hs)
    exact ⟨c 0,restrict8 hc⟩
  rintro ⟨a,ha⟩
  have hz := (value_zero_iff (by norm_num)).mpr z8_sum
  apply (value_zero_iff (by norm_num)).mp
  rw [ha,map_smul,hz,smul_zero]

theorem zero20_iff (A : ℕ → ℚ) :
    HasSum (term 1 (-1024) 20 A) 0 ↔
      ∃ a b : ℚ, array 20 A = a • array 20 zr + b • array 20 zi := by
  constructor
  · intro hs
    obtain ⟨c,hc⟩ := zero_representation (pack_zero (k:=6) (D:=-1024) (N:=20) (A:=A)
      (by decide) (by decide) (by norm_num) rfl hs)
    exact ⟨c 1,c 2,restrict20 hc⟩
  rintro ⟨a,b,ha⟩
  have hr := (value_zero_iff (by norm_num)).mpr zr_sum
  have hi := (value_zero_iff (by norm_num)).mpr zi_sum
  apply (value_zero_iff (by norm_num)).mp
  rw [ha,map_add,map_smul,map_smul,hr,hi,smul_zero,smul_zero,add_zero]

theorem finrank_ker8 : finrank ℚ (value 16 8).ker = 1 := short8_rank zero8_iff

theorem finrank_ker20 : finrank ℚ (value (-1024) 20).ker = 2 := short20_rank zero20_iff

theorem ker8_iff (x : Fin 8 → ℚ) :
    value 16 8 x = 0 ↔ ∃ a : ℚ, x = a • array 8 z8 := by
  have h := (value_zero_iff (by norm_num)).trans (zero8_iff (extend x))
  rw [array_extend] at h
  exact h

theorem ker20_iff (x : Fin 20 → ℚ) :
    value (-1024) 20 x = 0 ↔ ∃ a b : ℚ, x = a • array 20 zr + b • array 20 zi := by
  have h := (value_zero_iff (by norm_num)).trans (zero20_iff (extend x))
  rw [array_extend] at h
  exact h

theorem same_value8_iff (x y : Fin 8 → ℚ) :
    value 16 8 x = value 16 8 y ↔ ∃ a : ℚ, x = y + a • array 8 z8 := by
  rw [← sub_eq_zero,← map_sub,ker8_iff]
  exact exists_congr fun _ => by rw [sub_eq_iff_eq_add']

theorem same_value20_iff (x y : Fin 20 → ℚ) :
    value (-1024) 20 x = value (-1024) 20 y ↔
      ∃ a b : ℚ, x = y + (a • array 20 zr + b • array 20 zi) := by
  rw [← sub_eq_zero,← map_sub,ker20_iff]
  exact exists_congr fun _ => exists_congr fun _ => by rw [sub_eq_iff_eq_add']

#print axioms zero8_iff
#print axioms zero20_iff
#print axioms finrank_ker8
#print axioms finrank_ker20
#print axioms ker8_iff
#print axioms ker20_iff
#print axioms same_value8_iff
#print axioms same_value20_iff
end BBP.SmallKernel
end
