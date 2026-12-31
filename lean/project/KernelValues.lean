import KernelTests

/-! # The six independent values on the common grid -/

noncomputable section
namespace BBP.SmallKernel
open BBP.Transform BBP.Formal94 BBP.Full Real Module Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def idx : Fin 6 → Fin 92 := ![1,2,9,10,11,0]

theorem idx_independent : LinearIndependent ℚ (rows ∘ idx) :=
  independent92.comp idx (by unfold Function.Injective; decide +kernel)

theorem pack_value {D : ℚ} {N k : ℕ} {A : ℕ → ℚ} {x : ℝ}
    (hk : 0 < k) (hn : 0 < N) (hb : D^k = 2^60) (hl : k*N = 120)
    (hs : HasSum (term 1 D N A) (x*π)) :
    value (2^60) 120 (arr (pack D N A)) = x := by
  have ht : 1 < |D^k| := by rw [hb]; norm_num
  have he := (value_iff ht).mpr (pack_sum hk hn hs)
  rw [hb,hl] at he
  exact he

theorem pack_zero {D : ℚ} {N k : ℕ} {A : ℕ → ℚ}
    (hk : 0 < k) (hn : 0 < N) (hb : D^k = 2^60) (hl : k*N = 120)
    (hs : HasSum (term 1 D N A) 0) :
    value (2^60) 120 (arr (pack D N A)) = 0 :=
  pack_value hk hn hb hl (by rw [zero_mul]; exact hs)

theorem values_first (hs : HasSum (term 1 4096 24 root3) (√3 * π)) (i : Fin 6) :
    value (2^60) 120 (vec (Fin.castAdd 7 i)) = rows (idx i) := by
  fin_cases i
  · exact ref_value.trans value2.symm
  · exact pack_value (k:=20) (D:=-8) (N:=6) (A:=num 2) (x:=rows 2)
      (by decide) (by decide) (by norm_num) rfl (has92 2)
  · exact pack_value (k:=6) (D:=-1024) (N:=20) (A:=num 9) (x:=rows 9)
      (by decide) (by decide) (by norm_num) rfl (has92 9)
  · exact pack_value (k:=6) (D:=-1024) (N:=20) (A:=num 10) (x:=rows 10)
      (by decide) (by decide) (by norm_num) rfl (has92 10)
  · exact pack_value (k:=6) (D:=-1024) (N:=20) (A:=num 11) (x:=rows 11)
      (by decide) (by decide) (by norm_num) rfl (has92 11)
  · exact (pack_value (k:=5) (D:=4096) (N:=24) (A:=root3) (x:=√3)
      (by decide) (by decide) (by norm_num) rfl hs).trans value1.symm

variable (h₁ : ∀ i : Fin 6, value (2^60) 120 (vec (Fin.castAdd 7 i)) = rows (idx i))
    (h₀ : ∀ j : Fin 7, value (2^60) 120 (zeroVec j) = 0)
include h₁ h₀

theorem vec_admissible (i : Fin 13) : vec i ∈ admissible := by
  change IsAlgebraic ℚ (value (2^60) 120 (vec i))
  refine Fin.addCases (m:=6) (n:=7) ?_ ?_ i
  · intro j
    rw [h₁]
    exact algebraic92 _
  · intro j
    change IsAlgebraic ℚ (value (2^60) 120 (zeroVec j))
    rw [h₀]
    exact isAlgebraic_zero

theorem vec_zero_split {c : Fin 13 → ℚ} {a : Fin 120 → ℚ}
    (h : ∑ i, c i • vec i = a) (ha : value (2^60) 120 a = 0) :
    (∀ i : Fin 6, c (Fin.castAdd 7 i) = 0) ∧
      ∑ j : Fin 7, c (Fin.natAdd 6 j) • zeroVec j = a := by
  rw [Fin.sum_univ_add (a:=6) (b:=7)] at h
  change (∑ i : Fin 6, c (Fin.castAdd 7 i) • vec (Fin.castAdd 7 i)) +
    (∑ j : Fin 7, c (Fin.natAdd 6 j) • zeroVec j) = a at h
  have he := congrArg (value (2^60) 120) h
  simp only [map_add, map_sum, map_smul, h₁, h₀, smul_zero, sum_const_zero, add_zero, ha] at he
  have hf := Fintype.linearIndependent_iff.mp idx_independent (fun i => c (Fin.castAdd 7 i)) he
  refine ⟨hf,?_⟩
  simpa only [hf, zero_smul, sum_const_zero, zero_add] using h

theorem vec_independent : LinearIndependent ℚ vec := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  obtain ⟨hf,hz⟩ := vec_zero_split h₁ h₀ h (map_zero _)
  exact Fin.addCases (m:=6) (n:=7) hf
    (Fintype.linearIndependent_iff.mp zeroVec_independent (fun j => c (Fin.natAdd 6 j)) hz) i

theorem span_of_bound (hb : finrank ℚ admissible ≤ 13) :
    Submodule.span ℚ (Set.range vec) = admissible := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact vec_admissible h₁ h₀ i
  · rw [finrank_span_eq_card (vec_independent h₁ h₀), Fintype.card_fin]
    exact hb

#print axioms values_first
#print axioms vec_zero_split
#print axioms span_of_bound
end BBP.SmallKernel
end
