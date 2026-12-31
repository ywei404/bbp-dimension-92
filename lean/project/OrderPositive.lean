import OrderSines

/-! # Thirty-four witnesses for the five admissible odd prime orders

Each proof names a row in the zero-based list of the 92 multipliers.
The rows correspond respectively to R4 and R5, R27 through R30,
R43, R45, R47, R49, R51, R53 and R71 through R92.
-/

noncomputable section
namespace BBP.Prime13
open Real BBP.Full BBP.Stage BBP.Sevens
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

theorem represented3 {a : ℕ} (ha : 1 ≤ a) (hap : a < 3) : Represented 3 a := by
  interval_cases a
  · refine represented_of_row 3 ?_ sqrt_three_in_space
    simpa only [Nat.cast_ofNat, Nat.cast_one] using value4
  · refine represented_of_row 4 ?_ sqrt_three_in_space
    rw [value5, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

#print axioms represented3

theorem represented5 {a : ℕ} (ha : 1 ≤ a) (hap : a < 5) : Represented 5 a := by
  interval_cases a
  · refine represented_of_row 26 ?_ fifth_large
    simpa only [Nat.cast_ofNat, Nat.cast_one] using value27
  · refine represented_of_row 27 ?_ fifth_small
    simpa only [Nat.cast_ofNat, Nat.cast_one] using value28
  · refine represented_of_row 28 ?_ fifth_small
    simpa only [Nat.cast_ofNat, Nat.cast_one] using value29
  · refine represented_of_row 29 ?_ fifth_large
    simpa only [Nat.cast_ofNat, Nat.cast_one] using value30

#print axioms represented5

theorem represented7 {a : ℕ} (ha : 1 ≤ a) (hap : a < 7) : Represented 7 a := by
  interval_cases a
  · refine represented_of_row 42 ?_ seventh_cosecants.2.2
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value43
  · refine represented_of_row 44 ?_ seventh_cosecants.1
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value45
  · refine represented_of_row 46 ?_ seventh_cosecants.2.1
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value47
  · refine represented_of_row 48 ?_ seventh_cosecants.2.1
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value49
  · refine represented_of_row 50 ?_ seventh_cosecants.1
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value51
  · refine represented_of_row 52 ?_ seventh_cosecants.2.2
    simpa only [cs, Nat.cast_ofNat, Nat.cast_one] using value53

#print axioms represented7

theorem represented11 {a : ℕ} (ha : 1 ≤ a) (hap : a < 11) : Represented 11 a := by
  refine represented_of_row ⟨69 + a, by omega⟩ ?_
    (weighted_in_sineSpace (p := 11) (by decide) w11 ((2 * a) % 11))
  interval_cases a <;> rfl

#print axioms represented11

theorem represented13 {a : ℕ} (ha : 1 ≤ a) (hap : a < 13) : Represented 13 a := by
  refine represented_of_row ⟨79 + a, by omega⟩ ?_
    (weighted_in_sineSpace (p := 13) (by decide) w13 ((2 * a) % 13))
  interval_cases a <;> rfl

#print axioms represented13

/-- The positive implication, including all nonzero exponents for each order. -/
theorem positive_orders {p a : ℕ} (ha : 1 ≤ a) (hap : a < p)
    (h : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)) : Represented p a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact represented3 ha hap
  · exact represented5 ha hap
  · exact represented7 ha hap
  · exact represented11 ha hap
  · exact represented13 ha hap

#print axioms positive_orders
end BBP.Prime13
