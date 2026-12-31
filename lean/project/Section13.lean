import Presentation

/-!
# A basis of 94 formal series in the 104-row catalogue

This interface uses the actual evaluation by summing the coefficients,
without any choice of linear extension in its statement. A dependency
of the 104 row labels and a zero series at the point of evaluation are
distinct notions. The two different nullity calculations are given below.
-/
noncomputable section
namespace BBP.Formal94
open Module Submodule

abbrev Row := Fin 92 ⊕ Fin 12

def H : Row → Series := Sum.elim mainH starH

def H₁ (r : Row) : ℝ := ∑' z, (H r z : ℝ)

/-- The basis consists of R1 through R92, then R96 and R98. -/
def selected : Fin 92 ⊕ Fin 2 → Series :=
  Sum.elim mainH ![starH 3, starH 5]

theorem span_all : span ℚ (Set.range H) = catalogue := by
  rw [H, Set.Sum.elim_range]
  rfl

theorem row_mem (r : Row) : H r ∈ catalogue := by
  rw [← span_all]
  exact subset_span (Set.mem_range_self r)

theorem H₁_agrees : H₁ = eval ∘ H := by
  funext i
  exact (evaluation_on_catalogue (row_mem i)).tsum_eq

theorem span_values : span ℚ (Set.range H₁) = catalogue.map eval := by
  rw [H₁_agrees, Set.range_comp, ← map_span, span_all]

theorem selected_span : span ℚ (Set.range selected) = catalogue := by
  rw [selected, Set.Sum.elim_range, Matrix.range_cons_cons_empty, span_union]
  exact span_with_two.symm

theorem independent94 : LinearIndependent ℚ selected := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, selected_span,
    formal_dimension_94, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- On the 104 labels there are ten independent coefficient relations
and twelve independent real-value relations. -/
theorem relation_counts :
    finrank ℚ (LinearMap.ker (Fintype.linearCombination ℚ H)) = 10 ∧
    finrank ℚ (LinearMap.ker (Fintype.linearCombination ℚ H₁)) = 12 := by
  have a := (Fintype.linearCombination ℚ H).finrank_range_add_finrank_ker
  have b := (Fintype.linearCombination ℚ H₁).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, span_all, formal_dimension_94] at a
  rw [Fintype.range_linearCombination, span_values, catalogue_dimensions.2.1] at b
  have c : finrank ℚ (Row → ℚ) = 104 := by simp [Row]
  omega

/-- The section's dimension statements and the exact kernel, with the
zero condition expressed as a convergent sum of the full array. -/
theorem formal_and_evaluated :
    finrank ℚ (span ℚ (Set.range H)) = 94 ∧
    finrank ℚ (span ℚ (Set.range H₁)) = 92 ∧
    LinearIndependent ℚ selected ∧ span ℚ (Set.range selected) = span ℚ (Set.range H) ∧
    LinearIndependent ℚ ![Δ₁, Δ₂] ∧
    ∀ f : Series, (f ∈ span ℚ (Set.range H) ∧ HasSum (fun z => (f z : ℝ)) 0) ↔
      f ∈ span ℚ ({Δ₁, Δ₂} : Set Series) := by
  rw [span_all, span_values]
  exact ⟨formal_dimension_94, catalogue_dimensions.2.1, independent94,
    selected_span, zero_independent, zero_iff⟩

#print axioms H₁_agrees
#print axioms independent94
#print axioms relation_counts
#print axioms formal_and_evaluated
#print axioms exact_lift_iff_germ_eq
#print axioms all_twelve_irreducible
#print axioms six_zero_classes

end BBP.Formal94
end
