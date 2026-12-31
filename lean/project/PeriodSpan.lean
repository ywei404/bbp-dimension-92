import PeriodPreprint

/-! Exact scope of the linear period input on regular functions regarded
as functions of the comparison point. No independence of the displayed
generators is needed. -/
noncomputable section
namespace BBP.Period
variable {N : ℕ} {X : Type}
set_option maxHeartbeats 700000

def periodGenerator (D : Fin N → X → ℂ) (t : X → ℂ) : Option (Fin N) → X → ℂ
  | none => fun Q => (t Q)^2
  | some j => D j

def periodSpan (D : Fin N → X → ℂ) (t : X → ℂ) : Submodule Coeff (X → ℂ) :=
  Submodule.span Coeff (Set.range (periodGenerator D t))

theorem generators (D : Fin N → X → ℂ) (t : X → ℂ) :
    Set.range (periodGenerator D t) = insert (fun Q => t Q^2) (Set.range D) := by
  ext f
  constructor
  · rintro ⟨_ | j,rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩

theorem span_finite (D : Fin N → X → ℂ) (t : X → ℂ) :
    FiniteDimensional Coeff (periodSpan D t) :=
  Module.Finite.span_of_finite Coeff (Set.finite_range _)

theorem period_eval (D : Fin N → X → ℂ) (t : X → ℂ) (a : Option (Fin N) → Coeff) (Q : X) :
    (∑ u, a u • periodGenerator D t u) Q =
      (∑ j, (a (some j):ℂ) * D j Q) + (a none:ℂ)*t Q^2 := by
  rw [Fintype.sum_option,Pi.add_apply,Finset.sum_apply,add_comm]
  rfl

theorem linear_iff_injective (P : X) (D : Fin N → X → ℂ) (t : X → ℂ) :
    LinearPeriod P D t ↔ Set.InjOn (fun f : X → ℂ => f P) (periodSpan D t : Set (X → ℂ)) := by
  constructor
  · intro h f hf g hg he
    have hm : f - g ∈ periodSpan D t := (periodSpan D t).sub_mem hf hg
    rw [periodSpan,Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨a,ha⟩ := hm
    have h0 : (∑ u, a u • periodGenerator D t u) P = 0 := by
      rw [ha,Pi.sub_apply]
      exact sub_eq_zero.mpr he
    rw [period_eval] at h0
    apply sub_eq_zero.mp
    rw [← ha]
    funext Q
    rw [period_eval]
    exact h _ _ (fun j => mem_algebraicClosure_iff.mp (a (some j)).property)
      (mem_algebraicClosure_iff.mp (a none).property) h0 Q
  · intro h w c hw hc he Q
    let a : Option (Fin N) → Coeff
      | none => ⟨c,mem_algebraicClosure_iff.mpr hc⟩
      | some j => ⟨w j,mem_algebraicClosure_iff.mpr (hw j)⟩
    let f := ∑ u, a u • periodGenerator D t u
    have hm : f ∈ periodSpan D t := by
      rw [periodSpan,Submodule.mem_span_range_iff_exists_fun]
      exact ⟨a,rfl⟩
    have hv : f P = 0 := (period_eval D t a P).trans he
    have h0 : f = 0 := h hm (periodSpan D t).zero_mem hv
    exact (period_eval D t a Q).symm.trans (congrFun h0 Q)

namespace Family
variable (s : Family)
theorem from_finite_injectivity
    (h : ∀ N B hn hb, let f := s.frame N B hn hb; Set.InjOn (fun a => a f.P) (periodSpan (corner f.M) f.t : Set (s.X N B → ℂ))) :
    Conclusion := by
  apply s.classification
  intro N B hn hb
  exact (linear_iff_injective _ _ _).mpr (h N B hn hb)
end Family

#print axioms span_finite
#print axioms linear_iff_injective
#print axioms Family.from_finite_injectivity
end BBP.Period
end

