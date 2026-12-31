import SummandFiltration
import GeoRelative
import PeriodPreprint
import OrbitAmbient

/-! Section 23. Identification of a twisted dilogarithm matrix with the
comparison matrix on a direct summand of the smooth pair. -/
noncomputable section
namespace BBP.Period
open BBP.Summand BBP.Geometry
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- The standard comparison formula on the original relative H² with
Tate twist. The comparison on H³ of the smooth pair is not assumed. -/
structure DilogComparison (z : ℂ) (A : BMatrix) where
  sys : System ℂ z
  B : Module.Basis (Fin 3) ℂ sys.betti.twist
  D : Module.Basis (Fin 3) ℂ sys.deRham.twist
  columns : ∀ k, sys.deRhamMap.twist.symm (D k) = ∑ i, A i k • B i

/-- A compatible split occurrence, including its actual matrix on H³. -/
def Occurs (z : ℂ) (A : BMatrix) : Prop :=
  ∃ (S : System ℂ z) (b : Split S.betti) (d : Split S.deRham) (e : Split S.etale)
    (B : Module.Basis (Fin 3) ℂ S.betti.twist) (D : Module.Basis (Fin 3) ℂ S.deRham.twist),
    Respects S.deRhamMap b d ∧ Respects S.etaleMap b e ∧
    (∀ k, S.deRhamMap.rel.symm (d.inc (D k)) = ∑ i, A i k • b.inc (B i)) ∧
    (∀ k, b.proj (S.deRhamMap.rel.symm (d.inc (D k))) = ∑ i, A i k • B i) ∧
    ∀ (FB : Step S.betti) (FD : Step S.deRham) (FE : Step S.etale),
      b.preserves FB ∧ d.preserves FD ∧ e.preserves FE

theorem occurs {z : ℂ} {A : BMatrix} (d : DilogComparison z A) : Occurs z A := by
  let S := d.sys
  have he (k : Fin 3) : S.deRhamMap.rel.symm (S.deRhamSplit.inc (d.D k)) =
      ∑ i, A i k • S.bettiSplit.inc (d.B i) := by
    have hh := S.deRham_square.inc (S.deRhamMap.twist.symm (d.D k))
    rw [LinearEquiv.apply_symm_apply] at hh
    rw [← hh,LinearEquiv.symm_apply_apply]
    have hcol : S.deRhamMap.twist.symm (d.D k) = _ := d.columns k
    rw [hcol,map_sum]
    simp only [map_smul]
  refine ⟨S,S.bettiSplit,S.deRhamSplit,S.etaleSplit,d.B,d.D,S.deRham_square,
    S.etale_square,he,?_,?_⟩
  · intro k
    rw [he]
    simp only [map_sum,map_smul,S.bettiSplit.retract]
  · intro FB FD FE
    exact (S.filtered_realizations FB FD FE).2.2

namespace GridData
variable {N : ℕ} {B : ℚ} {X : Type} {g : GridData N B} (f : g.Model X)

/-- These are the coefficients of the simultaneous twisted system. -/
def TwistedBlock (j : Fin N) : BMatrix := f.t f.P • f.M j f.P

/-- The geometric hypotheses of the smooth-pair application of the orbit input. -/
def Presented : Prop := ∀ j,
  IsAlgebraic ℚ (g.node j) ∧ g.node j ≠ 0 ∧ g.node j ≠ 1 ∧
    SmoothPairData (g.node j) ∧ Occurs (g.node j) (TwistedBlock f j)

theorem presented (r : ∀ j, DilogComparison (g.node j) (TwistedBlock f j)) :
    Presented f := by
  intro j
  exact ⟨node_alg g.hn g.root g.power j, (g.regular j).1, (g.regular j).2,
    smooth_pair _, occurs (r j)⟩

/-- The form of the orbit input used in the text, for the simultaneous
direct sum with twists undone and the Tate line. -/
theorem via_direct (r : ∀ j, DilogComparison (g.node j) (TwistedBlock f j))
    (s : BettiSystem f.P f.M f.t)
    (ho : Presented f → s.DirectOrbitAssertion) (hd : s.DensityAssertion) : f.L :=
  linear_of_direct_orbit s (ho (presented f r)) hd

theorem via_twisted (r : ∀ j, DilogComparison (g.node j) (TwistedBlock f j))
    (s : BettiSystem f.P f.M f.t)
    (ho : Presented f → s.TwistedOrbitAssertion) (hd : s.DensityAssertion) : f.L :=
  linear_of_twisted_orbit s (by rw [f.tate];exact tau_ne) (ho (presented f r)) hd

end GridData

#print axioms occurs
#print axioms GridData.presented
#print axioms GridData.via_direct
#print axioms GridData.via_twisted
end BBP.Period
end

