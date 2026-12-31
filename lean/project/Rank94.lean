import Mathlib

/-!
# Dimension before and after evaluation

A family of 92 independent evaluations and two independent vanishing series
give a direct sum once the ten other rows have been reduced to these 94.
No finite-dimensionality assumption on the ambient space is needed.
-/

namespace BBP.Formal94

open Module Submodule

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- The two independent zero relations span the entire evaluation kernel
on the catalogue. Evaluation is injective on the principal subspace. -/
theorem rank94 (E : V →ₗ[ℚ] ℝ) (v : Fin 92 → V) (u w : V) (S : Submodule ℚ V)
    (hi : LinearIndependent ℚ (E ∘ v)) (hu : E u = 0) (hw : E w = 0)
    (hind : LinearIndependent ℚ ![u, w])
    (hS : S = Submodule.span ℚ (Set.range v) ⊔ Submodule.span ℚ ({u, w} : Set V)) :
    Module.finrank ℚ S = 94 ∧ Module.finrank ℚ (S.map E) = 92 ∧
    S ⊓ LinearMap.ker E = Submodule.span ℚ ({u, w} : Set V) ∧
    Module.finrank ℚ ↥(S ⊓ LinearMap.ker E) = 2 ∧
    Set.InjOn E ↑(Submodule.span ℚ (Set.range v)) := by
  let P := span ℚ (Set.range v)
  let Z := span ℚ ({u, w} : Set V)
  have hP : finrank ℚ P = 92 := by
    unfold P
    rw [finrank_span_eq_card (hi.of_comp E)]
    simp
  have hZ : finrank ℚ Z = 2 := by
    unfold Z
    rw [← Matrix.range_cons_cons_empty u w ![], finrank_span_eq_card hind]
    simp
  have hker : Z ≤ LinearMap.ker E := by
    apply span_le.mpr
    simp [Set.insert_subset_iff, hu, hw]
  have hinj : Set.InjOn E ↑P := by
    unfold P
    rw [← Finsupp.range_linearCombination, LinearMap.coe_range]
    rw [LinearIndependent, Finsupp.linearCombination_linear_comp, LinearMap.coe_comp] at hi
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
    exact congrArg (Finsupp.linearCombination ℚ v) (hi he)
  have hdis : Disjoint P (LinearMap.ker E) := by
    apply Submodule.disjoint_def.mpr
    intro x hx h
    exact hinj hx (zero_mem P) ((LinearMap.mem_ker.mp h).trans (map_zero E).symm)
  have hres : S ⊓ LinearMap.ker E = Z := by
    rw [hS, sup_comm, sup_inf_assoc_of_le P hker, hdis.eq_bot, sup_bot_eq]
  refine ⟨?_, ?_, hres, by rw [hres, hZ], hinj⟩
  · have : Module.Finite ℚ P := Module.Finite.span_of_finite ℚ (Set.finite_range v)
    have : Module.Finite ℚ Z := Module.Finite.span_of_finite ℚ (Set.toFinite _)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq P Z
    rw [(hdis.mono_right hker).eq_bot, finrank_bot, add_zero, hP, hZ] at hd
    rw [hS]
    exact hd
  · have hz : Z.map E = ⊥ := by
      rw [← le_bot_iff, Submodule.map_le_iff_le_comap]
      exact hker
    rw [hS, Submodule.map_sup, hz, sup_bot_eq, Submodule.map_span, ← Set.range_comp,
      finrank_span_eq_card hi]
    simp

#print axioms rank94

end BBP.Formal94

