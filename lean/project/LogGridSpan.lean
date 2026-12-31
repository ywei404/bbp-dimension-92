import LogGridBound
import LogGridSums

/-! # Exact spanning sets on the three non-dyadic grids -/
noncomputable section
namespace BBP.LogGrid
open Module BBP.Prime13 BBP.Prime13.Small.Orbit BBP.SmallKernel
open BBP.Mix BBP.Transform
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

variable {N U V E : ℕ} {x y w : Fin N → ℚ}

theorem pair_span {P : Submodule ℚ (Fin N → ℚ)} (h : finrank ℚ P ≤ 2)
    (hx : x ∈ P) (hy : y ∈ P) (i j : Fin N)
    (hdet : x i * y j ≠ x j * y i) :
    P = Submodule.span ℚ (Set.range ![x,y]) := by
  have hi : LinearIndependent ℚ ![x,y] := by
    apply linearIndependent_fin2.mpr
    change y ≠ 0 ∧ ∀ a : ℚ, a • y ≠ x
    constructor
    · intro he
      exact hdet (by rw [he];simp)
    intro a he
    apply hdet
    rw [← he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx
    · exact hy
  rw [finrank_span_eq_card hi,Fintype.card_fin]
  exact h

theorem pair_coordinates {P : Submodule ℚ (Fin N → ℚ)} (h : finrank ℚ P ≤ 2)
    (hx : x ∈ P) (hy : y ∈ P) (i j : Fin N)
    (hdet : x i * y j ≠ x j * y i) (hw : w ∈ P) :
    ∃ a b : ℚ, w = a • x + b • y := by
  rw [pair_span h hx hy i j hdet,Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c,hc⟩ := hw
  rw [Fin.sum_univ_two] at hc
  exact ⟨c 0,c 1,hc.symm⟩

theorem single_span {P : Submodule ℚ (Fin N → ℚ)} (h : finrank ℚ P ≤ 1)
    (hx : x ∈ P) (i : Fin N) (hi : x i ≠ 0) :
    P = Submodule.span ℚ {x} := by
  have hn : x ≠ 0 := fun e => hi (congrFun e i)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact hx
  rw [finrank_span_singleton hn]
  exact h

private theorem one {A : ℕ → ℚ} (hb : 1 < |((U:ℚ)/V)^E|)
    (hs : HasSum (term 1 (((U:ℚ)/V)^E) (2*E*1) A) 0) :
    array (2*E*1) A ∈ compact U V 1 E 1 :=
  (mem_compact hb).mpr ⟨fun _ _ _ _ => Subsingleton.elim _ _,hs⟩

theorem bound31 : finrank ℚ (compact 3 1 1 12 1) ≤ 2 :=
  compact_bound (S := [(1,[-3,0,1]),(2,[3,0,1]),(6,[3,-3,1])]) (D := 6)
    (by change _ ∈ support31; unfold support31; apply List.mem_append_left; exact List.mem_cons_self ..)
    (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by decide)

theorem bound32 : finrank ℚ (compact 3 2 1 12 1) ≤ 2 :=
  compact_bound (S := [(1,[-3,0,2]),(12,[9,-18,18,-12,4])]) (D := 6)
    (by change _ ∈ support32; unfold support32; apply List.mem_append_left; exact List.mem_cons_self ..)
    (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) (by decide)

theorem bound43 : finrank ℚ (compact 4 3 1 6 1) ≤ 1 :=
  compact_bound (S := [(1,[-4,0,3]),(6,[4,-6,3])]) (D := 4)
    (by change _ ∈ support43; unfold support43; apply List.mem_append_left; exact List.mem_cons_self ..)
    (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) (by decide)

private theorem mem31 {A : ℕ → ℚ} (h : HasSum (term 1 (3^12) 24 A) 0) :
    array 24 A ∈ compact 3 1 1 12 1 :=
  one (by norm_num) (by rw [show (↑(3:ℕ):ℚ)/↑(1:ℕ) = 3 by norm_num]; exact h)

theorem span31 (A : ℕ → ℚ) (h : HasSum (term 1 (3^12) 24 A) 0) :
    ∃ a b : ℚ, array 24 A = a • array 24 (pack 729 12 d3) + b • array 24 t3 :=
  pair_coordinates bound31 (mem31 d3_zero) (mem31 t3_sum) 0 22
    (by decide +kernel) (mem31 h)

theorem span32 (A : ℕ → ℚ) (h : HasSum (term 1 ((3/2)^12) 24 A) 0) :
    ∃ a b : ℚ, array 24 A = a • array 24 d5 + b • array 24 t32 :=
  pair_coordinates bound32 (one (by norm_num) d5_zero) (one (by norm_num) t32_sum) 0 22
    (by decide +kernel) (one (by norm_num) h)

theorem span43 (A : ℕ → ℚ) (h : HasSum (term 1 ((4/3)^6) 12 A) 0) :
    ∃ a : ℚ, array 12 A = a • array 12 d4 := by
  have hx : array 12 d4 ∈ compact 4 3 1 6 1 := one (by norm_num) d4_zero
  have hw : array 12 A ∈ compact 4 3 1 6 1 := one (by norm_num) h
  rw [single_span bound43 hx 0 (by decide +kernel),Submodule.mem_span_singleton] at hw
  obtain ⟨a,ha⟩ := hw
  exact ⟨a,ha.symm⟩

#print axioms span31
#print axioms span32
#print axioms span43
end BBP.LogGrid
end
