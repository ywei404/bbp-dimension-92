import Witness
import Rank94

/-! # Section 13. The twelve stars before and after evaluation -/
noncomputable section
namespace BBP.Formal94
open Module Submodule

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem main_mem (i : Fin 92) : mainH i ∈ catalogue :=
  subset_span (Or.inl (Set.mem_range_self i))

theorem star_mem (i : Fin 12) : starH i ∈ catalogue :=
  subset_span (Or.inr (Set.mem_range_self i))

theorem span_criterion (W : Submodule ℚ Series)
    (m : ∀ i, mainH i ∈ W) (a : starH 3 ∈ W) (b : starH 5 ∈ W) :
    catalogue ≤ W := by
  apply span_le.mpr
  rintro f (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact m i
  change starH i ∈ W
  fin_cases i
  · change starH 0 ∈ W
    rw [before93]
    exact W.add_mem (m _) (m _)
  · change starH 1 ∈ W
    rw [before94]
    exact W.sub_mem (m _) (m _)
  · change starH 2 ∈ W
    rw [before95]
    exact W.sub_mem a b
  · exact a
  · change starH 4 ∈ W
    rw [before97]
    exact W.add_mem a b
  · exact b
  · change starH 6 ∈ W
    rw [before99]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))
  · change starH 7 ∈ W
    rw [before100]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))
  · change starH 8 ∈ W
    rw [before101]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))
  · change starH 9 ∈ W
    rw [before102]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))
  · change starH 10 ∈ W
    rw [before103]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))
  · change starH 11 ∈ W
    rw [before104]
    exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))

theorem principal_le : principal ≤ catalogue := span_le.mpr (by
  rintro _ ⟨i,rfl⟩
  exact main_mem i)

theorem span_with_two :
    catalogue = principal ⊔ span ℚ ({starH 3, starH 5} : Set Series) := by
  refine le_antisymm (span_criterion _ (fun i => ?_) ?_ ?_) (sup_le principal_le ?_)
  · exact Submodule.mem_sup_left (subset_span (Set.mem_range_self i))
  · exact Submodule.mem_sup_right (subset_span (by simp))
  · exact Submodule.mem_sup_right (subset_span (by simp))
  · apply span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨star_mem _, star_mem _⟩

theorem decomposition : catalogue = principal ⊔ span ℚ ({Δ₁, Δ₂} : Set Series) := by
  let W := principal ⊔ span ℚ ({Δ₁, Δ₂} : Set Series)
  have hm (i : Fin 92) : mainH i ∈ W :=
    Submodule.mem_sup_left (subset_span (Set.mem_range_self i))
  have h₁ : Δ₁ ∈ W := Submodule.mem_sup_right (subset_span (by simp))
  have h₂ : Δ₂ ∈ W := Submodule.mem_sup_right (subset_span (by simp))
  refine le_antisymm (span_criterion W hm ?_ ?_) (sup_le principal_le ?_)
  · simpa only [Δ₁, sub_add_cancel] using W.add_mem h₁ (hm 17)
  · simpa only [Δ₂, sub_add_cancel] using W.add_mem h₂ (hm 16)
  · apply span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨catalogue.sub_mem (star_mem 3) (main_mem 17),
      catalogue.sub_mem (star_mem 5) (main_mem 16)⟩

theorem catalogue_summable : catalogue ≤ convergent :=
  span_criterion _ (fun i => (main_sum i).summable) row96_sum.summable row98_sum.summable

/-- On every vector under consideration the linear map actually sums the series. -/
theorem evaluation_on_catalogue {f : Series} (hf : f ∈ catalogue) :
    HasSum (fun z => (f z : ℝ)) (eval f) := by
  have hs : Summable (fun z => (f z : ℝ)) := catalogue_summable hf
  rw [eval_sum hs.hasSum]
  exact hs.hasSum

/-- Both dimensions, the full evaluation kernel, and injectivity on R1–R92. -/
theorem catalogue_dimensions :
    finrank ℚ catalogue = 94 ∧ finrank ℚ (catalogue.map eval) = 92 ∧
    catalogue ⊓ LinearMap.ker eval = span ℚ ({Δ₁, Δ₂} : Set Series) ∧
    finrank ℚ ↥(catalogue ⊓ LinearMap.ker eval) = 2 ∧
    Set.InjOn eval ↑principal :=
  rank94 eval mainH Δ₁ Δ₂ catalogue main_independent zero_relations.1 zero_relations.2
    zero_independent decomposition

theorem formal_dimension_94 : finrank ℚ catalogue = 94 := catalogue_dimensions.1

theorem evaluated_dimension_92 :
    finrank ℚ ↥(span ℚ (Set.range (eval ∘ mainH) ∪ Set.range (eval ∘ starH))) = 92 := by
  have h := catalogue_dimensions.2.1
  rw [catalogue, map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp] at h
  exact h

/-- A statement using the analytic zero condition directly, with no extension in it. -/
theorem zero_iff (f : Series) :
    (f ∈ catalogue ∧ HasSum (fun z => (f z : ℝ)) 0) ↔
      f ∈ span ℚ ({Δ₁, Δ₂} : Set Series) := by
  rw [← catalogue_dimensions.2.2.1, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · exact fun h => ⟨h.1, eval_sum h.2⟩
  · rintro ⟨h, e⟩
    exact ⟨h, e ▸ evaluation_on_catalogue h⟩

#print axioms span_with_two
#print axioms decomposition
#print axioms evaluation_on_catalogue
#print axioms catalogue_dimensions
#print axioms formal_dimension_94
#print axioms evaluated_dimension_92
#print axioms zero_iff

end BBP.Formal94
end
