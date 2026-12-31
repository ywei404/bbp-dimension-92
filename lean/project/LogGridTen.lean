import CubicBasis
import LogGridHigh

/-! # The ten-dimensional contribution of higher dyadic residues -/
noncomputable section
namespace BBP.LogGrid
open Module Finset BBP.SmallKernel BBP.Transform BBP.Prime13.Small.Orbit BBP.Upper
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {h r N : ℕ}

private theorem conv (A : ℕ → ℚ) : Summable (term 2 (2^60) N A) :=
  Mixed.convergence _ _ _ _ (by norm_num)

def atTwo (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] ℝ where
  toFun x := ∑' n : ℕ, term 2 (2^60) N (extend x) n
  map_add' := by
    intro x y
    rw [← (conv (N:=N) (extend x)).tsum_add (conv (extend y))]
    refine tsum_congr fun n => ?_
    simp only [term,← mul_add,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N),Pi.add_apply,Rat.cast_add,add_div]
  map_smul' := by
    intro q x
    rw [RingHom.id_apply,Rat.smul_def,← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [term,term,mul_left_comm (q:ℝ)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N),Pi.smul_apply,smul_eq_mul,Rat.cast_mul,
      mul_div_assoc]

theorem atTwo_sum {A : ℕ → ℚ} {x : ℝ} (hs : HasSum (term 2 (2^60) N A) x) :
    atTwo N (array N A) = x := by
  change (∑' n, term 2 (2^60) N (extend (array N A)) n) = x
  rw [← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term,term]
  congr 1
  exact sum_congr rfl fun _ hj => by rw [extend_array hj]

def highPart (h r : ℕ) : Submodule ℚ ℝ := (compact 2 1 h 60 r).map (atTwo (120*h))

theorem high_supported (hh : h=2 ∨ h=3 ∨ h=5) :
    (⟨h,60,24,Endpoint.small21⟩ : Grid) ∈ support21 := by
  unfold support21
  iterate 9 apply List.mem_append_left
  unfold grids21_00
  rcases hh with rfl|rfl|rfl
  · apply List.mem_cons_of_mem
    exact List.mem_cons_self ..
  · iterate 2 apply List.mem_cons_of_mem
    exact List.mem_cons_self ..
  · iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self ..

theorem high_bound (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) :
    finrank ℚ (compact 2 1 h 60 r) ≤ Z 2 h :=
  compact_bound (U:=2) (V:=1) (high_supported hh) (Or.inl ⟨rfl,rfl⟩) hr

theorem high_estimate (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) :
    Estimate (highPart h r) (Z 2 h) :=
  ⟨by unfold highPart;infer_instance,(Submodule.finrank_map_le _ _).trans (high_bound hh hr)⟩

def tenSpace := highPart 2 1 ⊔ highPart 3 1 ⊔ highPart 3 2 ⊔ highPart 5 1 ⊔
  highPart 5 2 ⊔ highPart 5 3 ⊔ highPart 5 4

theorem ten_estimate : Estimate tenSpace 10 := by
  have bh (h r : ℕ) (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) :=
    high_estimate hh hr
  have hx := bh 2 1 (by decide) (by decide)
  have hx := hx.join (bh 3 1 (by decide) (by decide))
  have hx := hx.join (bh 3 2 (by decide) (by decide))
  have hx := hx.join (bh 5 1 (by decide) (by decide))
  have hx := hx.join (bh 5 2 (by decide) (by decide))
  have hx := hx.join (bh 5 3 (by decide) (by decide))
  exact hx.join (bh 5 4 (by decide) (by decide))

theorem ten_mem {A : ℕ → ℚ} {x : ℝ}
    (hh : h=2 ∨ h=3 ∨ h=5) (hr : 0 < r) (hr' : r ≤ h) (hc : r.Coprime h)
    (hm : array (120*h) A ∈ compact 2 1 h 60 r) (hs : HasSum (term 2 (2^60) (120*h) A) x) :
    x ∈ tenSpace := by
  have hx : x ∈ highPart h r := ⟨array (120*h) A,hm,atTwo_sum hs⟩
  suffices highPart h r ≤ tenSpace from this hx
  unfold tenSpace
  rcases hh with rfl|rfl|rfl <;> interval_cases r <;> first | (exfalso; exact (by revert hc; decide)) |
    (repeat' first | exact le_sup_right | exact le_rfl | apply le_sup_of_le_left)

theorem ten : ∃ P : Submodule ℚ ℝ, finrank ℚ P ≤ 10 ∧
    ∀ {h r : ℕ} {A : ℕ → ℚ} {x : ℝ},
    (h=2 ∨ h=3 ∨ h=5) → 0 < r → r ≤ h → r.Coprime h →
    array (120*h) A ∈ compact 2 1 h 60 r → HasSum (term 2 (2^60) (120*h) A) x → x ∈ P :=
  ⟨tenSpace,ten_estimate.2,fun hh hr hr' hc hm hs => ten_mem hh hr hr' hc hm hs⟩

#print axioms ten_estimate
#print axioms ten
end BBP.LogGrid
end
