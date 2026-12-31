import SevenTypes
import LogGridSums

/-! # Degree-one zero relations for all seven primitive blocks
The five dyadic relations used below are in the logarithmic kernel
at lengths 8, 20 and 24. For D1 and D6 we first regroup their series.
Uniqueness of the sum gives the converse to regrouping because the
original series is summable. -/
noncomputable section
namespace BBP.Seven
open BBP.Mix BBP.SmallKernel BBP.Transform BBP.LogGrid

set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def vector : Row → ℕ → ℚ := ![d1,d2,d3,d4,d5,d6,d7]

theorem vector_pair (i : Mix.Row) : vector i.castSucc = num i := by
  fin_cases i <;> rfl

private theorem zero_iff {D : ℚ} {N : ℕ} {A : ℕ → ℚ} (h : 1 < |D|) :
    HasSum (term 1 D N A) 0 ↔ value D N (array N A) = 0 := by
  simpa using (value_iff (A:=A) (N:=N) (x:=0) h).symm

private theorem ungroup {D : ℚ} {N k : ℕ} {A : ℕ → ℚ}
    (hd : 1 < |D|) (hn : 0 < N) (hk : 0 < k)
    (h : HasSum (term 1 (D^k) (k*N) (pack D N A)) 0) : HasSum (term 1 D N A) 0 := by
  have hs := value_sum (N:=N) hd A
  rwa [← (pack_sum hk hn hs).unique h]

private theorem first : HasSum (term 1 64 6 d1) 0 := by
  apply (pad_iff 1 64 6 d1 (by decide : 0 < (2:ℕ)) 0).mp
  apply ungroup (k:=2) (by norm_num) (by decide) (by decide)
  rw [show (64:ℚ)^2 = 4096 by norm_num,show 2*(2*6:ℕ) = 24 by rfl,
    zero_iff (by norm_num)]
  have e : array 24 (pack 64 12 (pad 1 2 d1)) = (36:ℚ) • array 24 extra1 := by
    funext i
    exact (show ∀ i : Fin 24, pack 64 12 (pad 1 2 d1) (i.val+1) =
      36 * extra1 (i.val+1) by decide +kernel) i
  rw [show (2*6:ℕ) = 12 by rfl, e, map_smul, (zero_iff (D:=4096) (by norm_num)).mp extra1_sum, smul_zero]

private theorem second : HasSum (term 1 16 8 d2) 0 := by
  have e : array 8 d2 = (32:ℚ) • array 8 z8 := by
    funext i
    exact (show ∀ i : Fin 8, d2 (i.val+1) = 32 * z8 (i.val+1) by decide +kernel) i
  rw [zero_iff (by norm_num),e,map_smul,(zero_iff (D:=16) (by norm_num)).mp z8_sum,smul_zero]

private theorem third : HasSum (term 1 729 12 d3) 0 := by
  apply ungroup (k:=2) (by norm_num) (by decide) (by decide)
  rw [show (729:ℚ)^2 = 3^12 by norm_num]
  exact d3_zero

private theorem sixth : HasSum (term 1 (-64) 12 d6) 0 := by
  apply ungroup (k:=2) (by norm_num) (by decide) (by decide)
  have h := pack_sum (k:=3) (N:=8) (D:=16) (by decide) (by decide) z8_sum
  rw [show (16:ℚ)^3 = 4096 by norm_num, show 3*(8:ℕ) = 24 by rfl] at h
  have e : array 24 (pack (-64) 12 d6) = (288/5:ℚ) • array 24 (pack 16 8 z8) -
      (144/5:ℚ) • array 24 extra2 := by
    funext i
    exact (show ∀ i : Fin 24, pack (-64) 12 d6 (i.val+1) =
      (288/5:ℚ) * pack 16 8 z8 (i.val+1) - (144/5:ℚ) * extra2 (i.val+1) by decide +kernel) i
  rw [show (-64:ℚ)^2 = 4096 by norm_num,show 2*(12:ℕ) = 24 by rfl,
    zero_iff (by norm_num),e,map_sub,map_smul,map_smul,
    (zero_iff (D:=4096) (by norm_num)).mp h,(zero_iff (D:=4096) (by norm_num)).mp extra2_sum,smul_zero,smul_zero,sub_zero]

private theorem seventh : HasSum (term 1 (-1024) 20 d7) 0 := by
  have e : array 20 d7 = (80/3:ℚ) • array 20 zr := by
    funext i
    exact (show ∀ i : Fin 20, d7 (i.val+1) = (80/3:ℚ) * zr (i.val+1) by decide +kernel) i
  rw [zero_iff (by norm_num),e,map_smul,(zero_iff (D:=-1024) (by norm_num)).mp zr_sum,smul_zero]

theorem log_zeros (i : Row) : HasSum (term 1 (radix i) (length i) (vector i)) 0 := by
  fin_cases i
  · exact first
  · exact second
  · exact third
  · exact (by rw [show (4096/729:ℚ) = (4/3)^6 by norm_num]; exact d4_zero :
      HasSum (term 1 (4096/729) 12 d4) 0)
  · exact (by rw [show (531441/4096:ℚ) = (3/2)^12 by norm_num]; exact d5_zero :
      HasSum (term 1 (531441/4096) 24 d5) 0)
  · exact sixth
  · exact seventh

#print axioms log_zeros
end BBP.Seven
end
