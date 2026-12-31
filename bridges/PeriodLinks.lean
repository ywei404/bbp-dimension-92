import I180All
/-! # Statements 35–38. Conditional conclusions and their distinct inputs. -/
noncomputable section
namespace BBP.Period
open BBP.Second BBP.Transform BBP.Grid BBP.Summand BBP.Summand.Model

def BothTests : Prop :=
  ∀ {N : ℕ} {B : ℚ} {x : ℝ} {A : ℕ → ℚ}, 0 < N → 1 < |B| →
    IsAlgebraic ℚ x → HasSum (term 2 B N A) (x*Real.pi^2) →
    HasSum (term 1 B N A) 0 ∧ Cert (fun n => (pack B N A n:ℂ)) (x:ℂ)

theorem tests_and_classification (h : AllGrids) : BothTests ∧ Conclusion := by
  refine ⟨?_,conditional_classification h⟩
  intro N B x A hn hb hx hs
  exact local_bridge (local_input h hn hb) hn hb hx hs

/-- Smoothness is unconditional. Realization of a summand uses the supplied theory. -/
theorem smooth_and_split {z : ℂ} {M : BMatrix} {t : ℂ} (r : RelativeData z M t) :
    (Algebra.Smooth ℂ (BBP.Geometry.CoordinateRing false z) ∧
     Algebra.Smooth ℂ (BBP.Geometry.CoordinateRing true z)) ∧
    Occurs z (t • M) ∧
    ∃ (i : Twist r.H z →ₗ[ℂ] r.H.H (totalPair z false) 3)
      (p : r.H.H (totalPair z false) 3 →ₗ[ℂ] Twist r.H z),
      (∀ x, p (i x) = x) ∧
      ∀ y, i (p y) = y - r.H.pull ((sY z false).comp (pY z false)) 3 y :=
  ⟨BBP.Geometry.smooth_both z, r.occurrence,
    smooth_pair_summand r.exactness r.products r.sheaves⟩

namespace Family
variable (s : Family)

theorem via_relative_models (R : s.RelativeModels) (G : s.Groups)
    (ho : ∀ N B hn hb, GridData.Presented (s.frame N B hn hb) →
      (G N B hn hb).DirectOrbitAssertion)
    (hd : ∀ N B hn hb, (G N B hn hb).DensityAssertion) :
    AllGrids ∧ BothTests ∧ Conclusion := by
  have h := s.grids (s.linear_of_two_inputs (s.geometric_data R G) ho hd)
  exact ⟨h,tests_and_classification h⟩

theorem via_preprint (a : s.FullData) (h : s.Preprint a) :
    AllGrids ∧ BothTests ∧ Conclusion := by
  have l := s.grids (s.linear_input_of_preprint a h)
  exact ⟨l,tests_and_classification l⟩

end Family
end BBP.Period
end

#print axioms BBP.Period.tests_and_classification
#print axioms BBP.Period.smooth_and_split
#print axioms BBP.Period.Family.via_relative_models
#print axioms BBP.Period.Family.via_preprint
