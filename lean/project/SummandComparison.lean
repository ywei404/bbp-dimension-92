import SummandTransfer
import GeoFinal

/-! # Compatible realization of the dilogarithm summand

The common comparison field is a parameter. The long exact sequence,
homotopy invariance, direct-image detection, the product formula and
the comparison formalism are explicit hypotheses. The geometric charts
and homotopies used in their application are proved in GeoFinal.
-/
noncomputable section
namespace BBP.Summand

variable {K : Type} [Field K] {D E : Diagram K}

/-- A specified copy of the twisted relative group together with both
arrows and the formula for the projector. -/
structure Split (D : Diagram K) where
  inc : D.twist →ₗ[K] D.rel
  proj : D.rel →ₗ[K] D.twist
  retract : ∀ x, proj (inc x) = x
  projector : ∀ y, inc (proj y) = y - D.relAct y

def Diagram.split (h : D.Laws) (t : D.Inputs) : Split D :=
  ⟨Diagram.inclusion h t, Diagram.projection h t, Diagram.project_include h t,
    Diagram.include_project h t⟩

structure Respects (c : Comparison D E) (a : Split D) (b : Split E) : Prop where
  inc : ∀ x, c.rel (a.inc x) = b.inc (c.twist x)
  proj : ∀ y, c.twist (a.proj y) = b.proj (c.rel y)

theorem Comparison.respects (c : Comparison D E) (h : D.Laws) (t : D.Inputs) :
    Respects c (Diagram.split h t) (Diagram.split (c.laws h) (c.inputs t)) :=
  ⟨c.natural_inclusion h t,c.natural_projection h t⟩

/-- Input diagrams for the three realizations, with comparison expressed
after scalar extension. There are no splitting maps in these inputs. -/
structure System (K : Type) [Field K] (z : ℂ) where
  theory : Theory K
  betti : Diagram K
  deRham : Diagram K
  etale : Diagram K
  input : Betti theory z betti
  deRhamMap : Comparison betti deRham
  etaleMap : Comparison betti etale

namespace System

variable {z : ℂ} (S : System K z)

def compatible : Prop :=
  ∃ (b : Split S.betti) (d : Split S.deRham) (e : Split S.etale),
    Respects S.deRhamMap b d ∧ Respects S.etaleMap b e

theorem laws : S.betti.Laws := S.input.laws (Geometry.smooth_pair z)
theorem inputs : S.betti.Inputs := S.input.inputs (Geometry.smooth_pair z)

def bettiSplit : Split S.betti := Diagram.split S.laws S.inputs

def deRhamSplit : Split S.deRham :=
  Diagram.split (S.deRhamMap.laws S.laws) (S.deRhamMap.inputs S.inputs)

def etaleSplit : Split S.etale :=
  Diagram.split (S.etaleMap.laws S.laws) (S.etaleMap.inputs S.inputs)

theorem deRham_square : Respects S.deRhamMap S.bettiSplit S.deRhamSplit :=
  S.deRhamMap.respects S.laws S.inputs

theorem etale_square : Respects S.etaleMap S.bettiSplit S.etaleSplit :=
  S.etaleMap.respects S.laws S.inputs

theorem realizations : S.compatible :=
  ⟨S.bettiSplit,S.deRhamSplit,S.etaleSplit,S.deRham_square,S.etale_square⟩

end System

#print axioms Comparison.respects
#print axioms System.deRham_square
#print axioms System.etale_square
#print axioms System.realizations

end BBP.Summand
end

