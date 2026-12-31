import Mathlib

/-! Explicit rational bounds on π using the two alternating series of Machin's formula. -/
namespace BBP.I180
open Real Finset

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
/-- The first n terms for arctan (1/v), in the order used in the supplement. -/
def atanSum (v : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => atanSum v k + (-1)^k / ((v : ℚ)^(2*k+1) * (↑(2*k+1 : ℕ) : ℚ))

def pl : ℚ := 16*atanSum 5 84 - 4*atanSum 239 85
def pu : ℚ := 16*atanSum 5 85 - 4*atanSum 239 84

theorem machin : π = 16*arctan (1/5) - 4*arctan (1/239) := by
  rw [one_div, one_div]
  linarith only [four_mul_arctan_inv_5_sub_arctan_inv_239]

lemma atanSum_cast (v n : ℕ) :
    (atanSum v n : ℝ) =
      ∑ k ∈ range n, (-1:ℝ)^k * (((v:ℝ)⁻¹)^(2*k+1) / (↑(2*k+1 : ℕ) : ℝ)) := by
  induction n with
  | zero => simp [atanSum]
  | succ n ih =>
    rw [atanSum, sum_range_succ, Rat.cast_add, ih]
    push_cast
    congr 1
    rw [inv_pow, ← div_div, div_eq_mul_inv ((-1:ℝ)^n), mul_div_assoc]

/-- Consecutive even and odd partial sums enclose the exact arctangent. -/
theorem atan_bounds (v : ℕ) (hv : 1 < v) (k : ℕ) :
    (atanSum v (2*k) : ℝ) ≤ arctan (1/(v:ℝ)) ∧
      arctan (1/(v:ℝ)) ≤ (atanSum v (2*k+1) : ℝ) := by
  rw [one_div, atanSum_cast, atanSum_cast]
  have hv' : (1:ℝ) < v := by exact_mod_cast hv
  let x := (v:ℝ)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x < 1 := inv_lt_one_of_one_lt₀ hv'
  let f (j : ℕ) : ℝ := x^(2*j+1) / (↑(2*j+1 : ℕ) : ℝ)
  have ha : Antitone f := by
    intro i j h
    have hij : 2*i+1 ≤ 2*j+1 := by omega
    exact div_le_div₀ (pow_nonneg hx _) (pow_le_pow_of_le_one hx h1.le hij)
      (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hij)
  have hs : HasSum (fun j => (-1:ℝ)^j * f j) (arctan x) := by
    simpa only [f, mul_div_assoc] using
      hasSum_arctan (x:=x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact h1)
  exact ⟨ha.alternating_series_le_tendsto hs.tendsto_sum_nat k,
         ha.tendsto_le_alternating_series hs.tendsto_sum_nat k⟩

/-- The signs of the two coefficients determine which endpoints to subtract. -/
theorem pi_bounds : (pl : ℝ) ≤ Real.pi ∧ Real.pi ≤ (pu : ℝ) := by
  have h5 : (atanSum 5 84 : ℝ) ≤ arctan (1/5) ∧ arctan (1/5) ≤ (atanSum 5 85 : ℝ) := by
    simpa only [Nat.cast_ofNat] using atan_bounds 5 (by decide) 42
  have h239 : (atanSum 239 84 : ℝ) ≤ arctan (1/239) ∧
      arctan (1/239) ≤ (atanSum 239 85 : ℝ) := by
    simpa only [Nat.cast_ofNat] using atan_bounds 239 (by decide) 42
  rw [machin]
  unfold pl pu
  push_cast
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left h5.1 (by norm_num))
                    (mul_le_mul_of_nonneg_left h239.2 (by norm_num)),
         sub_le_sub (mul_le_mul_of_nonneg_left h5.2 (by norm_num))
                    (mul_le_mul_of_nonneg_left h239.1 (by norm_num))⟩

theorem pi_rat : 3 < pl ∧ pl < pu ∧ pu < 4 := by decide +kernel

#print axioms machin
#print axioms atanSum_cast
#print axioms atan_bounds
#print axioms pi_bounds
#print axioms pi_rat

end BBP.I180
