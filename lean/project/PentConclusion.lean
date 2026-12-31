import PentApply
import PentSeven

/-! The actual table and the corrected class of the seven terms. -/
namespace BBP.Pent
open Complex BBP.Abel
set_option maxHeartbeats 1500000

/-- The corrected cubic constraint of Section 18.1 for every embedding.
Both choices of the quadratic generator use the same logarithmic splitting. -/
theorem corrected_constraint {u : ℂ} (hu : u^3 = 2) (L : Logs) (h : encompasses u L) :
    (4:ℤ) • seven (1/u) (fun a => (9:ℤ) • R L a - R L (a^3)) = 0 := by
  rw [← seed_effects hu]
  exact (apply_all hu h).2

theorem certificate34 {u : ℂ} (hu : u^3 = 2) :
    table.length = 34 ∧ seeds.length = 7 ∧
    ∃ L : Logs, encompasses u L ∧
      (∀ x ∈ table, Direct u I L x ∧ Direct u (-I) L x) ∧
      (4:ℤ) • seven (1/u) (fun a => (9:ℤ) • R L a - R L (a^3)) = 0 := by
  obtain ⟨L,h,p,_⟩ := simultaneous hu
  exact ⟨lengths.1,lengths.2,L,h,p,corrected_constraint hu L h⟩

#check certificate34
#print axioms certificate34
#print axioms corrected_constraint
end BBP.Pent
