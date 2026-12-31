import KernelValues

/-! # Restriction of the common kernel to the two original periods -/

noncomputable section
namespace BBP.SmallKernel
open BBP.Transform Module Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

theorem value_zero_iff {B : ℚ} {N : ℕ} {A : ℕ → ℚ} (hb : 1 < |B|) :
    value B N (array N A) = 0 ↔ HasSum (term 1 B N A) 0 := by
  simpa only [zero_mul] using (value_iff (N:=N) (A:=A) (x:=0) hb)

private def first (N : ℕ) (hn : N ≤ 120) :
    (Fin 120 → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun a i := a (Fin.castLE hn i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem first_pack {N : ℕ} (hn : N ≤ 120) (D : ℚ) (A : ℕ → ℚ) :
    first N hn (arr (pack D N A)) = array N A := by
  funext i
  change pack D N A (i.val+1) = A (i.val+1)
  simpa using pack_at D N A 0 (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)

theorem restrict8 {A : ℕ → ℚ} {c : Fin 7 → ℚ}
    (h : ∑ j, c j • zeroVec j = arr (pack 16 8 A)) :
    array 8 A = c 0 • array 8 z8 := by
  have hf := coeff8_zero h
  rw [sum_eq_single_of_mem 0 (mem_univ _)
    (fun i _ hi => by rw [hf i hi,zero_smul])] at h
  change c 0 • arr (pack 16 8 z8) = arr (pack 16 8 A) at h
  have ht := congrArg (first 8 (by decide)) h
  rw [map_smul,first_pack,first_pack] at ht
  exact ht.symm

theorem restrict20 {A : ℕ → ℚ} {c : Fin 7 → ℚ}
    (h : ∑ j, c j • zeroVec j = arr (pack (-1024) 20 A)) :
    array 20 A = c 1 • array 20 zr + c 2 • array 20 zi := by
  have hf := coeff20_zero h
  have hs : ∑ i ∈ ({1,2} : Finset (Fin 7)), c i • zeroVec i = ∑ i, c i • zeroVec i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [hf i hi.1 hi.2,zero_smul]
  rw [← hs,sum_pair (by decide : (1:Fin 7) ≠ 2)] at h
  change c 1 • arr (pack (-1024) 20 zr) + c 2 • arr (pack (-1024) 20 zi) =
    arr (pack (-1024) 20 A) at h
  have ht := congrArg (first 20 (by decide)) h
  rw [map_add,map_smul,map_smul,first_pack,first_pack,first_pack] at ht
  exact ht.symm

theorem short8_rank
    (h : ∀ A, HasSum (term 1 16 8 A) 0 ↔ ∃ a : ℚ, array 8 A = a • array 8 z8) :
    finrank ℚ (value 16 8).ker = 1 := by
  have he : (value 16 8).ker = Submodule.span ℚ {array 8 z8} := by
    ext x
    have ht := (value_zero_iff (N:=8) (A:=extend x) (by norm_num : 1 < |(16:ℚ)|)).trans
      (h (extend x))
    rw [array_extend] at ht
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton,ht]
    exact exists_congr fun _ => eq_comm
  rw [he]
  apply finrank_span_singleton
  exact fun h => (show array 8 z8 0 ≠ 0 by decide +kernel) (congrFun h 0)

private theorem pairLI : LinearIndependent ℚ ![array 20 zr, array 20 zi] := by
  apply linearIndependent_fin2.mpr
  change array 20 zi ≠ 0 ∧ ∀ a : ℚ, a • array 20 zi ≠ array 20 zr
  constructor
  · exact fun h => (show array 20 zi 1 ≠ 0 by decide +kernel) (congrFun h 1)
  intro a h
  have ht := congrFun h 1
  rw [Pi.smul_apply, smul_eq_mul, show array 20 zi 1 = 3/2 by decide +kernel,
    show array 20 zr 1 = 0 by decide +kernel] at ht
  have ha : a = 0 := by linarith
  rw [ha, zero_smul] at h
  exact (show array 20 zr 0 ≠ 0 by decide +kernel) (congrFun h.symm 0)

theorem short20_rank
    (h : ∀ A, HasSum (term 1 (-1024) 20 A) 0 ↔
      ∃ a b : ℚ, array 20 A = a • array 20 zr + b • array 20 zi) :
    finrank ℚ (value (-1024) 20).ker = 2 := by
  have he : (value (-1024) 20).ker =
      Submodule.span ℚ (Set.range ![array 20 zr, array 20 zi]) := by
    ext x
    have ht := (value_zero_iff (N:=20) (A:=extend x) (by norm_num : 1 < |(-1024:ℚ)|)).trans
      (h (extend x))
    rw [array_extend] at ht
    rw [LinearMap.mem_ker,ht,Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a,b,hx⟩
      refine ⟨![a,b],?_⟩
      rw [Fin.sum_univ_two]
      exact hx.symm
    rintro ⟨c,hc⟩
    rw [Fin.sum_univ_two] at hc
    exact ⟨c 0,c 1,hc.symm⟩
  rw [he,finrank_span_eq_card pairLI,Fintype.card_fin]

#print axioms restrict8
#print axioms restrict20
#print axioms short8_rank
#print axioms short20_rank
end BBP.SmallKernel
end
