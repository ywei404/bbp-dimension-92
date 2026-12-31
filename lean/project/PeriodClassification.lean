import PeriodSigned

/-! All numerical conclusions of Section 22 under the uniform grid hypothesis.
For the quadratic obstruction the assumption is local to the stated block. -/
noncomputable section
namespace BBP.Period
open BBP.Second BBP.Seven BBP.Transform
open BBP.Dimension (u)
set_option maxHeartbeats 500000

def V₂ := Submodule.span ℚ actual

theorem lower_inclusion : cubicSpace ≤ V₂ := by
  intro x hx
  have hm : x ∈ multipliers := by rw [multiplier_space];exact hx
  obtain ⟨N,B,h⟩ := hm
  exact Submodule.subset_span ⟨N,B,actual_of_certified h⟩

theorem attainable (hu : AllGrids) : actual = multipliers := by
  ext x
  simp only [actual,multipliers,Set.mem_ofPred_eq,numerical_iff hu]

theorem dimension_three (hu : AllGrids) : Module.finrank ℚ V₂ = 3 := by
  unfold V₂
  rw [attainable hu]
  exact multiplier_dim

theorem only_cubic (hu : AllGrids) : V₂ = cubicSpace := by
  unfold V₂
  rw [attainable hu,multiplier_space,Submodule.span_eq]

theorem minimal_iff (hu : AllGrids) (x : ℝ) (N : ℕ) (B : ℚ) :
    Minimal (Numerical x) N B ↔ Minimal (Represents x) N B := by
  have he : Numerical x = Represents x := by
    funext L D
    exact propext (numerical_iff hu)
  rw [he]

def rationalRows : List (ℕ × ℚ) :=
  [(6,64),(8,16),(12,729),(12,4096/729),(24,531441/4096),(12,-64),(20,-1024)]

theorem rational_primitive (hu : AllGrids) {q : ℚ} (hq : q ≠ 0) (N : ℕ) (B : ℚ) :
    Minimal (Numerical q) N B ↔ (N,B) ∈ rationalRows :=
  (minimal_iff hu q N B).trans (seven_types hq N B)

theorem irrational_primitive (hu : AllGrids) {x : ℝ} (hx : x ∈ cubicSpace)
    (hi : ¬∃ q : ℚ, x=q) (N : ℕ) (B : ℚ) :
    Minimal (Numerical x) N B ↔ N=120 ∧ B=2^20 := by
  rw [show (2:ℚ)^20=1048576 by norm_num]
  exact (minimal_iff hu x N B).trans (irrational_minimal hx hi)

theorem irrational_all (hu : AllGrids) {x : ℝ} (hx : x ∈ cubicSpace)
    (hi : ¬∃ q : ℚ, x=q) (N : ℕ) (B : ℚ) :
    Numerical x N B ↔ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ N=120*k*m ∧ B=2^(20*k) :=
  (numerical_iff hu).trans (irrational_lifts (by rw [multiplier_space];exact hx) hi N B)

theorem quadratic_obstruction {m N : ℕ} {B : ℚ} {A : ℕ → ℚ}
    (hm : ¬IsSquare m) (hn : 0 < N) (hb : 1 < |B|)
    (hs : HasSum (term 2 B N A) (Real.sqrt (m:ℝ) * Real.pi^2)) :
    ¬ LocalInput N B := by
  intro h
  have halg : IsAlgebraic ℚ (Real.sqrt (m:ℝ)) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Real.sq_sqrt (by positivity)]
    have hi : IsIntegral ℚ (algebraMap ℚ ℝ m) := isIntegral_algebraMap
    simpa using hi.isAlgebraic
  exact excludes_square_root m hm
    (certified_classification (certified_of_local h ⟨hn,hb,halg,A,hs⟩)).1

/-- The definition of Numerical includes no coordinate or logarithmic test. -/
structure Conclusion : Prop where
  field_eq : actual = (IntermediateField.adjoin ℚ ({u} : Set ℝ) : Set ℝ)
  coefficients : ∀ x : ℝ, x ∈ actual ↔ ∃ a b c : ℚ, (a:ℝ) + b*u + c*u^2 = x
  vector_space : V₂ = cubicSpace
  dimension : Module.finrank ℚ V₂ = 3
  rational : ∀ (q : ℚ), q ≠ 0 → ∀ (N : ℕ) (B : ℚ),
    Minimal (Numerical q) N B ↔ (N,B) ∈ rationalRows
  rational_all : ∀ (q : ℚ), q ≠ 0 → ∀ (N : ℕ) (B : ℚ), Numerical q N B ↔ Supplied N B
  irrational : ∀ x ∈ cubicSpace, (¬∃ q : ℚ, x=q) → ∀ (N : ℕ) (B : ℚ),
    Minimal (Numerical x) N B ↔ N=120 ∧ B=2^20
  irrational_types : ∀ x ∈ cubicSpace, (¬∃ q : ℚ, x=q) → ∀ (N : ℕ) (B : ℚ),
    Numerical x N B ↔ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ N=120*k*m ∧ B=2^(20*k)

theorem conditional_classification (hu : AllGrids) : Conclusion := by
  refine ⟨(attainable hu).trans multiplier_field,?_, only_cubic hu,dimension_three hu,
    fun _ hq => rational_primitive hu hq, fun q hq N B => (numerical_iff hu).trans (rational_iff hq N B),
    fun _ hx hi => irrational_primitive hu hx hi,fun _ hx hi => irrational_all hu hx hi⟩
  intro x
  rw [attainable hu,multiplier_space]
  exact coordinates x

#print axioms lower_inclusion
#print axioms attainable
#print axioms dimension_three
#print axioms rational_primitive
#print axioms irrational_primitive
#print axioms irrational_all
#print axioms quadratic_obstruction
#print axioms conditional_classification
end BBP.Period
end

