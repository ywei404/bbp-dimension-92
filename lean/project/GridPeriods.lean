import GridReduce

/-!
# Shorter signed periods for the BBP and Bellard tests

A signed period of length 2b gives a positive period of length 4b.
Taking differences with multiples of the compressed period 120
reduces all shorter Bellard candidates to length 24 or 20.
-/
namespace BBP.Grid
open BBP.Mix

variable {C : ℕ → ℚ} {b : ℕ} {B : ℚ}

private theorem double_pos (ha : |B| = 2^b) (hp : Period C (2*b) B) :
    Period C (2*(2*b)) ((2:ℚ)^(2*b)) := by
  have h := hp.iterate 2
  rwa [← sq_abs B, ha, ← pow_mul, Nat.mul_comm b 2] at h

private theorem pos_diff (hp : Period C (2*(2*b)) ((2:ℚ)^(2*b)))
    (h120 : Period C 120 ((2:ℚ)^60)) (m n : ℕ) {d : ℕ}
    (he : 2*b*m = d + 60*n) : Period C (2*d) ((2:ℚ)^d) := by
  have hm := hp.iterate m
  rw [← pow_mul, show m * (2 * (2*b)) = 2*(2*b*m) by ring,
    he,mul_add,pow_add] at hm
  have hn := h120.iterate n
  rw [← pow_mul,show n*120 = 2*(60*n) by ring] at hn
  intro j hj
  specialize hm j hj
  rw [← add_assoc,hn _ (by omega),show C j / ((2:ℚ)^d * 2^(60*n)) = C j / 2^d / 2^(60*n) by
    simp only [div_eq_mul_inv,mul_inv,mul_assoc]] at hm
  exact (div_left_inj₀ (by positivity : (2:ℚ)^(60*n) ≠ 0)).mp hm

theorem twenty_period (hb : 0 < b) (ha : |B| = 2^b) (hp : Period C (2*b) B)
    (h120 : Period C 120 ((2:ℚ)^60)) (h : b < 10) :
    Period C 24 (2^12) ∨ Period C 20 (2^10) := by
  have hd := double_pos ha hp
  interval_cases b
  · exact .inl (pos_diff hd h120 6 0 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 3 0 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 2 0 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 9 1 (d := 12) rfl)
  · exact .inr (pos_diff hd h120 1 0 (d := 10) rfl)
  · exact .inl (pos_diff hd h120 1 0 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 18 4 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 12 3 (d := 12) rfl)
  · exact .inl (pos_diff hd h120 4 1 (d := 12) rfl)

theorem eight_period (hb : 0 < b) (ha : |B| = 2^b) (hp : Period C (2*b) B)
    (h : b < 4) : Period C 12 (2^6) ∨ Period C 4 (-4) := by
  have hd := double_pos ha hp
  interval_cases b
  · left
    convert hd.iterate 3 using 1
    norm_num
  · rcases (abs_eq (by positivity : (0:ℚ) ≤ 2^2)).mp ha with rfl|rfl
    · left
      convert hp.iterate 3 using 1
      norm_num
    · right
      convert hp using 1
      norm_num
  · exact .inl hd

#print axioms twenty_period
#print axioms eight_period
end BBP.Grid
