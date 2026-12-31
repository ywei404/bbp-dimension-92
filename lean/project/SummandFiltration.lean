import SummandComparison

/-! # Filtrations on the summand

At an arbitrary step of a filtration, strictness of the original maps
allows their inverses on images to preserve that step. This applies to
weight filtrations and to Hodge filtrations with the Tate shift already
included in the twisted group.
-/
noncomputable section
namespace BBP.Summand
variable {K : Type} [Field K] {D : Diagram K}
variable {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Standard strictness, written with a preimage in the specified step. -/
structure StrictStep (f : U →ₗ[K] V) (P : Submodule K U) (Q : Submodule K V) : Prop where
  maps : ∀ x ∈ P, f x ∈ Q
  lift : ∀ x, f x ∈ Q → ∃ y ∈ P, f y = f x

/-- The hypotheses concern only the original algebraic maps. -/
structure Step (D : Diagram K) where
  full : Submodule K D.full
  rel : Submodule K D.rel
  opened : Submodule K D.opened
  twist : Submodule K D.twist
  full_stable : ∀ x ∈ full, D.pFull.act x ∈ full
  rel_stable : ∀ x ∈ rel, D.relAct x ∈ rel
  forget : StrictStep D.forget full rel
  restrict : StrictStep D.restrict full opened
  cup : StrictStep D.cup twist opened

/-- Splitting at one filtration step. -/
def Split.preserves (s : Split D) (F : Step D) : Prop :=
  (∀ x ∈ F.twist, s.inc x ∈ F.rel) ∧ (∀ y ∈ F.rel, s.proj y ∈ F.twist)

namespace Step
open Diagram
variable (F : Step D) (h : D.Laws) (t : D.Inputs)

theorem include_step (x : D.twist) (hx : x ∈ F.twist) :
    inclusion h t x ∈ F.rel := by
  rw [include_lift]
  apply F.forget.maps
  have he : D.restrict (liftIso h t x) ∈ F.opened := by
    rw [lift_restrict]
    exact F.cup.maps x hx
  obtain ⟨v,hv,hv'⟩ := F.restrict.lift _ he
  exact t.bijective.1 hv' ▸ hv

theorem pull_step (v : LinearMap.ker D.pFull.act) (hv : D.forget v ∈ F.rel)
    (h : D.Laws) (t : D.Inputs) : v.val ∈ F.full := by
  obtain ⟨u,hu,hf⟩ := F.forget.lift _ hv
  have e : D.pFull.complement u = v := by
    apply (forget_bijective h.toTriple t).1
    apply Subtype.ext
    change D.forget (u - D.pFull.act u) = D.forget v.val
    rw [map_sub, h.forget_comm, hf, ← h.forget_comm,
      show D.pFull.act v.val = 0 from v.property, map_zero, sub_zero]
  rw [← e, SectionMaps.coe_complement]
  exact F.full.sub_mem hu (F.full_stable u hu)

theorem project_step (y : D.rel) (hy : y ∈ F.rel) :
    projection h t y ∈ F.twist := by
  let x := projection h t y
  have hy' : D.forget (liftIso h t x) ∈ F.rel := by
    rw [← include_lift]
    unfold x
    rw [include_project]
    exact F.rel.sub_mem hy (F.rel_stable y hy)
  have hc : D.cup x ∈ F.opened := by
    rw [← lift_restrict h t x]
    exact F.restrict.maps _ (F.pull_step _ hy' h t)
  obtain ⟨v,hv,hv'⟩ := F.cup.lift _ hc
  have ve : v = x := (cup_bijective h.toProduct).1 (Subtype.ext hv')
  change x ∈ F.twist
  exact ve ▸ hv

theorem filtered : (Diagram.split h t).preserves F :=
  ⟨F.include_step h t,F.project_step h t⟩

end Step

namespace System
variable {z : ℂ} (S : System K z)

/-- The very maps in the comparison squares also split each filtration
step, with no choices of compatible splittings. -/
theorem filtered_realizations
    (FB : Step S.betti) (FD : Step S.deRham) (FE : Step S.etale) :
    Respects S.deRhamMap S.bettiSplit S.deRhamSplit ∧
    Respects S.etaleMap S.bettiSplit S.etaleSplit ∧
    S.bettiSplit.preserves FB ∧ S.deRhamSplit.preserves FD ∧ S.etaleSplit.preserves FE :=
  ⟨S.deRham_square,S.etale_square,FB.filtered S.laws S.inputs,
    FD.filtered (S.deRhamMap.laws S.laws) (S.deRhamMap.inputs S.inputs),
    FE.filtered (S.etaleMap.laws S.laws) (S.etaleMap.inputs S.inputs)⟩

end System

#print axioms Step.filtered
#print axioms System.filtered_realizations

end BBP.Summand
end

