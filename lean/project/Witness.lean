import Catalogue
import Evaluation

/-! # Two independent zero relations on the common length 120 grid -/
noncomputable section
namespace BBP.Formal94
open BBP.Transform BBP.Full BBP.Evaluations

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem main_sum (i : Fin 92) :
    HasSum (fun z => (mainH i z : ℝ)) (piRows i) :=
  germ_sum (radix i) (radix92 i).2.1 (big92 i) (pos92 i) (has92 i)

theorem main_eval (i : Fin 92) : eval (mainH i) = piRows i :=
  eval_sum (main_sum i)

theorem main_independent : LinearIndependent ℚ (eval ∘ mainH) := by
  rw [show eval ∘ mainH = piRows by funext i; exact main_eval i]
  exact independentPi92

theorem row96_sum : HasSum (fun z => (starH 3 z : ℝ)) (piRows 17) := by
  rw [piRows, value18]
  exact germ_sum 2 (b := 10) (by decide) (by norm_num) (by decide) r96_angle

theorem row98_sum : HasSum (fun z => (starH 5 z : ℝ)) (piRows 16) := by
  rw [piRows, value17]
  exact germ_sum 2 (b := 10) (by decide) (by norm_num) (by decide) r98_angle

theorem zero_relations : eval Δ₁ = 0 ∧ eval Δ₂ = 0 := by
  simp only [Δ₁, Δ₂, map_sub, eval_sum row96_sum, eval_sum row98_sum, main_eval,
    sub_self, and_self]

/-- A coordinate comparison on the very same length 120 grid for both rows. -/
private theorem delta_at (A C : ℕ → ℚ) (n : ℕ) :
    (germ 2 10 (-1024) 40 C - germ 2 6 (-64) 24 A) (grid 2 30 120 n) =
      (pack (-1073741824) 120 (pack (-1024) 40 C) (n+1) -
       pack (-1073741824) 120 (pack (-64) 24 A) (n+1)) / ((n+1 : ℕ) : ℚ) := by
  rw [(common120 A C).1, (common120 A C).2, Pi.sub_apply,
    germ_grid _ _ _ (by decide) (by decide), germ_grid _ _ _ (by decide) (by decide),
    sub_div]

/-- Columns correspond to x^(1/2) and x^(3/2), with the denominator retained. -/
theorem witness_entries :
    Δ₁ (2, 1/2) = 2 ∧ Δ₁ (2, 3/2) = -5/3 ∧
    Δ₂ (2, 1/2) = -2 ∧ Δ₂ (2, 3/2) = 1 := by
  have h₀ : grid 2 30 120 0 = (2, 1/2) := by norm_num [grid]
  have h₂ : grid 2 30 120 2 = (2, 3/2) := by norm_num [grid]
  rw [← h₀, ← h₂]
  refine ⟨(delta_at A18 A96 0).trans ?_, (delta_at A18 A96 2).trans ?_,
    (delta_at A17 A98 0).trans ?_, (delta_at A17 A98 2).trans ?_⟩ <;> decide +kernel

/-- The manuscript uses the numerator matrix, hence the factor 3. -/
theorem numerator_det :
    Δ₁ (2, 1/2) * (3 * Δ₂ (2, 3/2)) - (3 * Δ₁ (2, 3/2)) * Δ₂ (2, 1/2) = -4 := by
  obtain ⟨a,b,c,d⟩ := witness_entries
  rw [a,b,c,d]
  norm_num

theorem zero_independent : LinearIndependent ℚ ![Δ₁, Δ₂] := by
  obtain ⟨a,b,c,d⟩ := witness_entries
  rw [linearIndependent_fin2]
  change Δ₂ ≠ 0 ∧ ∀ q : ℚ, q • Δ₂ ≠ Δ₁
  constructor
  · intro h
    rw [h, Pi.zero_apply] at d
    exact zero_ne_one d
  · intro q h
    have e := congrFun h (2, 1/2)
    have f := congrFun h (2, 3/2)
    simp only [Pi.smul_apply, smul_eq_mul, a,b,c,d] at e f
    linarith

#print axioms main_sum
#print axioms main_independent
#print axioms zero_relations
#print axioms witness_entries
#print axioms numerator_det
#print axioms zero_independent

end BBP.Formal94
end
