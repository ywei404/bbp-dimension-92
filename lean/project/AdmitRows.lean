import AdmitTrace
import AdmitTable

/-!
# Coefficientwise identification and the six-pair theorem

The real trace and its rational counterpart have four matching initial
values and the same order-four recurrence. The identities below therefore
hold at every positive index, before any evaluation of the series.
-/

noncomputable section
namespace BBP.Pairs
open BBP.Mix Real

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem trace_match (i : Row) (n : ℕ) :
    tracePair (beta i) (delta i) n = (T i n : ℝ) := by
  have ha : (traceA i : ℝ) = 2 * (1 - cos (2 * beta i)) := by
    rw [(angle_table i).1, traceA]
    push_cast
    rfl
  have hc : (traceC i : ℝ) = (traceA i : ℝ) - 2 * (qrow i : ℝ) *
      (1 + cos (2 * beta i)) := by
    rw [(angle_table i).1, traceC]
    push_cast
    rfl
  have hq := radius_row i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := trace_init (row_domain i) ha hc hq
  obtain ⟨e₀,e₁,e₂,e₃⟩ := T_init i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [h₀,e₀]; norm_num
    | 1 => rw [h₁,e₁]; push_cast; rfl
    | 2 => rw [h₂,e₂]; push_cast; rfl
    | 3 => rw [h₃,e₃]; push_cast; rfl
    | n+4 =>
      rw [trace_step (row_domain i) ha hc hq, T_step,
        ih (n+3) (by omega), ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega)]
      push_cast
      rfl

private theorem radial_match {r : ℝ} {q : ℚ} (hr : r^2 = (q:ℝ)) (n : ℕ) :
    (radial q n : ℝ) = (1 + (-1 : ℝ)^n) * r^n := by
  unfold radial
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [ite_eq_left h]
    push_cast
    rw [← hr, ← pow_mul, show 2 * (n / 2) = n by omega]
    have he : (-1 : ℝ)^n = 1 := by
      rw [show n = 2 * (n / 2) by omega, pow_mul]
      norm_num
    rw [he]
    ring
  · rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
    have he : (-1 : ℝ)^n = -1 := by
      rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    simp [he]

/-- The sixth undifferenced pair is 9/4 of D2 minus 5/4 of D6. -/
theorem raw_pair (i : Row) (j : ℕ) (hj : 0 < j) :
    raw (beta i) (delta i) j = (BBP.Mix.pair i j : ℝ) := by
  have e := trace_match i j
  rw [T, ite_eq_right hj.ne', Rat.cast_add, Rat.cast_div, radial_match (radius_row i)] at e
  have hq : (normalizer i : ℝ) ≠ 0 := by
    exact_mod_cast (table_positive i).2.2.ne'
  rw [raw, (angle_table i).2.2]
  calc
    _ = (normalizer i : ℝ) *
        (tracePair (beta i) (delta i) j -
         (1+(-1 : ℝ)^j) * radius (beta i) (delta i)^j) := by
      unfold tracePair wave
      ring
    _ = _ := by rw [e, add_sub_cancel_right, mul_div_cancel₀ _ hq]

theorem row_admissible (i : Row) : Admissible (beta i) (delta i) := by
  refine ⟨fun j hj => ⟨BBP.Mix.pair i j, raw_pair i j hj⟩,
    24, ((qrow i)^12)⁻¹, by decide, (table_positive i).2.1, ?_⟩
  intro j hj
  rw [raw_pair i (j+24) (by omega), raw_pair i j hj, pair_period24 i j hj, Rat.cast_div]

theorem admissible_iff {β δ : ℝ} (h : Domain β δ) :
    Admissible β δ ↔ Six β δ := by
  refine ⟨six_of_admissible h, ?_⟩
  intro hs
  obtain ⟨i,rfl,rfl⟩ := six_iff_rows.mp hs
  exact row_admissible i

theorem rows_injective {i j : Row} (hb : beta i = beta j) (hd : delta i = delta j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [beta,delta] at hb hd
  all_goals linarith [pi_pos]

/-- Uniqueness includes both the angular data and the entire sequence. -/
theorem complete_pairs (β δ : ℝ) :
    Domain β δ ∧ Admissible β δ ↔
      ∃! i : Row, β = beta i ∧ δ = delta i ∧
        ∀ j : ℕ, 0 < j → raw β δ j = (BBP.Mix.pair i j : ℝ) := by
  constructor
  · rintro ⟨h, a⟩
    obtain ⟨i,rfl,rfl⟩ := six_iff_rows.mp (six_of_admissible h a)
    exact ⟨i,⟨rfl,rfl,raw_pair i⟩,
      fun j hj => rows_injective hj.1.symm hj.2.1.symm⟩
  · rintro ⟨i,⟨rfl,rfl,_⟩,_⟩
    exact ⟨row_domain i, row_admissible i⟩

#print axioms trace_match
#print axioms raw_pair
#print axioms row_admissible
#print axioms admissible_iff
#print axioms complete_pairs

end BBP.Pairs
end
