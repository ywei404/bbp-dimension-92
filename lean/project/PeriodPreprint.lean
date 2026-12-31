import PeriodClassification
import OrbitFull

/-! Specialization of the full period-map assertion to every required
positive grid. The preprint assertion is a parameter of the theorem. -/
noncomputable section
namespace BBP.Period

/-- Data of the chosen comparison systems. No injectivity assertion
is included in this structure. -/
structure Family where
  grid : ∀ (N : ℕ) (B : ℚ), 0 < N → 1 < B → GridData N B
  X : ℕ → ℚ → Type
  frame : ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), (grid N B hn hb).Model (X N B)

namespace Family
variable (s : Family)

def LinearInput : Prop :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), (s.frame N B hn hb).L

theorem grids (h : s.LinearInput) : AllGrids :=
  fun N B hn hb => ⟨s.grid N B hn hb, s.X N B, s.frame N B hn hb, h N B hn hb⟩

theorem classification (h : s.LinearInput) : Conclusion :=
  conditional_classification (s.grids h)

abbrev FullData :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B),
    FullSystem (s.frame N B hn hb).P (s.frame N B hn hb).M (s.frame N B hn hb).t

/-- The global full-ring input applied to the required fields. -/
def Preprint (a : s.FullData) : Prop :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B), (a N B hn hb).PreprintAssertion

theorem linear_input_of_preprint (a : s.FullData) (h : s.Preprint a) : s.LinearInput :=
  fun N B hn hb => linear_of_preprint (a N B hn hb) (h N B hn hb)

theorem classification_of_preprint (a : s.FullData) (h : s.Preprint a) : Conclusion :=
  s.classification (s.linear_input_of_preprint a h)

#print axioms classification
#print axioms linear_input_of_preprint
#print axioms classification_of_preprint
end Family
end BBP.Period
end

