import PeriodGeometry

/-! The alternative preprint inputs use a single simultaneous comparison
system for all nodes and the Tate line on each grid. -/
noncomputable section
namespace BBP.Period
set_option maxHeartbeats 750000

namespace GridData
variable {N : ℕ} {B : ℚ} {X : Type} {g : GridData N B}

/-- Comparative data for the geometric route. Neither the orbit nor the
density assertion is a field of this structure. -/
structure Geometric (f : g.Model X) where
  realization : ∀ j, DilogComparison (g.node j) (TwistedBlock f j)
  group : BettiSystem f.P f.M f.t

namespace Geometric
variable {f : g.Model X} (G : Geometric f)

/-- The orbit input is used only for systems presented by smooth pairs,
on the direct sum of the summands with their twists removed. -/
def OrbitInput : Prop := Presented f → G.group.DirectOrbitAssertion
def DensityInput : Prop := G.group.DensityAssertion

theorem linear (ho : G.OrbitInput) (hd : G.DensityInput) : f.L :=
  via_direct f G.realization G.group ho hd

theorem twisted (ho : Presented f → G.group.TwistedOrbitAssertion)
    (hd : G.DensityInput) : f.L := via_twisted f G.realization G.group ho hd

theorem ambient (e : AmbientSummand G.group)
    (ho : Presented f → e.AmbientOrbitAssertion) (hd : G.DensityInput) : f.L :=
  linear_of_ambient_orbit G.group e (by rw [f.tate];exact tau_ne)
    (ho (presented f G.realization)) hd

end Geometric
end GridData

namespace Family
variable (s : Family)

abbrev GeometricData :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), GridData.Geometric (s.frame N B hn hb)

/-- Theorem 7.3 in the form used by Section 23. -/
def OrbitInput (G : s.GeometricData) : Prop :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), (G N B hn hb).OrbitInput

/-- Proposition 4.4 in the form used by Section 23. -/
def DensityInput (G : s.GeometricData) : Prop :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), (G N B hn hb).DensityInput

theorem linear_of_two_inputs (G : s.GeometricData) (ho : s.OrbitInput G)
    (hd : s.DensityInput G) : s.LinearInput :=
  fun N B hn hb => (G N B hn hb).linear (ho N B hn hb) (hd N B hn hb)

theorem classification_of_two_inputs (G : s.GeometricData) (ho : s.OrbitInput G)
    (hd : s.DensityInput G) : Conclusion :=
  s.classification (s.linear_of_two_inputs G ho hd)

end Family
#print axioms GridData.Geometric.linear
#print axioms GridData.Geometric.twisted
#print axioms GridData.Geometric.ambient
#print axioms Family.linear_of_two_inputs
#print axioms Family.classification_of_two_inputs
end BBP.Period
end

