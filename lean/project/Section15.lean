import Section14
import Primitive15

/-! # The paired classification and the two length cut-offs

The type statement quantifies over every integer length and rational base.
The degree-one result concerns the classes of the actual coefficient
arrays with their targets, relative to all strictly shorter inputs.
-/
noncomputable section

namespace BBP.Pairs
open BBP.Mix

theorem six_explicit (N : ℕ) (B : ℚ) :
    PrimitivePair N B ↔
      (N,B) ∈ ([(6,64),(8,16),(12,729),(12,4096/729),(24,531441/4096),(12,-64)] :
        List (ℕ × ℚ)) := by
  rw [exactly_six]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    fin_cases i <;> decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rintro (h|h|h|h|h|h)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

#print axioms six_explicit
end BBP.Pairs

namespace BBP.Grid
open BBP.Formal94 BBP.SmallKernel BBP.Transform Module

/-- Each nonzero vector of the evaluation kernel represents a nonzero
class. The domain of the kernel is exactly the printed block. -/
def KernelSurvives (N b : ℕ) (B : ℚ) : Prop :=
  ∀ A : ℕ → ℚ, HasSum (term 1 B N A) 0 → array N A ≠ 0 →
    (germ 2 b B N A,(0:ℝ)) ∉ generated N

theorem two_lengths :
    (HasSum (term 1 16 8 bbp) Real.pi ∧
      FormalIrreducible 16 8 bbp ∧
      (presentation 8).mkQ bbpRelation ≠ 0 ∧
      finrank ℚ (value 16 8).ker = 1 ∧ KernelSurvives 8 4 16) ∧
    (HasSum (term 1 (-1024) 20 bellard) Real.pi ∧
      FormalIrreducible (-1024) 20 bellard ∧
      (presentation 20).mkQ bellardRelation ≠ 0 ∧
      finrank ℚ (value (-1024) 20).ker = 2 ∧ KernelSurvives 20 10 (-1024)) ∧
    LinearIndependent ℚ ![(presentation 8).mkQ bbpRelation,
      (presentation 8).mkQ bellardRelation] :=
  ⟨⟨bbp_sum,bbp_irred,bbp_class,finrank_ker8,zero8_survives⟩,
   ⟨bellard_sum,bellard_irred,bellard_class,finrank_ker20,zero20_survives⟩,
   classes_independent⟩

#print axioms two_lengths
end BBP.Grid
end
