import I180EmbedDefs

/-! Archimedean estimates for a quadratic expression in a cube root of two.
The nonreal case treats both complex embeddings simultaneously. -/
noncomputable section
namespace BBP.I180

/-- The two rational endpoints fit strictly on opposite sides of the root. -/
theorem bracket : 0 < lo ∧ lo^3 < 2 ∧ 2 < hi^3 := by
  norm_num [hi,lo]

theorem cube_interval {r : ℝ} (hr : r^3 = 2) :
    (lo : ℝ) < r ∧ r < (hi : ℝ) := by
  have hodd : Odd (3 : ℕ) := ⟨1,rfl⟩
  constructor
  · apply hodd.pow_lt_pow.mp
    rw [hr]
    exact_mod_cast bracket.2.1
  · apply hodd.pow_lt_pow.mp
    rw [hr]
    exact_mod_cast bracket.2.2

/-- A single endpoint estimate controls both signed coefficient choices. -/
theorem endpoint_error (b c : ℚ) {r : ℝ} (hr : r^3 = 2) :
    |((b : ℝ) * r + c*r^2) - ((b : ℝ) * lo + c*(lo : ℝ)^2)| ≤ (eps b c : ℝ) := by
  obtain ⟨h1,h2⟩ := cube_interval hr
  have hl : (0 : ℝ) < lo := by exact_mod_cast bracket.1
  have hd : |r - (lo : ℝ)| ≤ (hi : ℝ) - lo := by
    rw [abs_of_pos (sub_pos.mpr h1)]
    linarith only [h2]
  have hs : |r^2 - (lo : ℝ)^2| ≤ (hi : ℝ)^2 - (lo : ℝ)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl.le h1.le 2))]
    linarith only [pow_le_pow_left₀ (hl.trans h1).le h2.le 2]
  rw [show ((b : ℝ) * r + c*r^2) - ((b : ℝ) * lo + c*(lo : ℝ)^2)
    = b * (r - (lo : ℝ)) + c * (r^2 - (lo : ℝ)^2) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,eps]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

private lemma val_re (a b c : ℚ) (u : ℂ) :
    (val a b c u).re = (a : ℝ) + b*u.re + c*(u.re^2-u.im^2) := by
  simp [val,pow_two]

private lemma val_im (a b c : ℚ) (u : ℂ) :
    (val a b c u).im = u.im * ((b : ℝ) + 2*c*u.re) := by
  simp [val,pow_two]
  ring

private lemma cube_parts {u : ℂ} (h : u^3 = 2) :
    u.re^3 - 3*u.re*u.im^2 = 2 ∧ u.im*(3*u.re^2 - u.im^2) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  norm_num [pow_succ] at h1 h2
  constructor
  · linear_combination h1
  · linear_combination h2

/-- At the real place, direct evaluation at the lower endpoint suffices. -/
theorem real_bound (a b c : ℚ) {u : ℂ} (h : u^3 = 2) (hi0 : u.im = 0) :
    |(val a b c u).re - (mid a b c false : ℝ)| ≤ (eps b c : ℝ) := by
  have hr : u.re^3 = 2 := by simpa [hi0] using (cube_parts h).1
  rw [val_re,hi0]
  simp only [mid,Bool.false_eq_true,ite_false]
  push_cast
  convert endpoint_error b c hr using 2
  ring

/-- If the real part is negative, minus twice that part is the positive
cube root. The imaginary component has absolute value at most this root. -/
private lemma pair_parts {u : ℂ} (h : u^3 = 2) (hi0 : u.im ≠ 0) :
    u.im^2 = 3*u.re^2 ∧ (-2*u.re)^3 = 2 ∧ |u.im| ≤ -2*u.re := by
  obtain ⟨h1,h2⟩ := cube_parts h
  have he := (mul_eq_zero.mp h2).resolve_left hi0
  have hs : u.im^2 = 3*u.re^2 := by linarith
  have hr : (-2*u.re)^3 = 2 := by rw [hs] at h1; linear_combination h1
  have hl : (0 : ℝ) < lo := by exact_mod_cast bracket.1
  have hp := hl.trans (cube_interval hr).1
  refine ⟨hs,hr,?_⟩
  nlinarith [sq_abs u.im,sq_nonneg u.re,abs_nonneg u.im]

/-- The common enclosure for the two conjugate, nonreal embeddings. -/
theorem pair_bound (a b c : ℚ) {u : ℂ} (h : u^3 = 2) (hi0 : u.im ≠ 0) :
    |(val a b c u).re - (mid a b c true : ℝ)| ≤ (eps b c : ℝ) ∧
    |(val a b c u).im| ≤ ((|b*lo-c*lo^2| + eps b c : ℚ) : ℝ) := by
  obtain ⟨hs,hr,he⟩ := pair_parts h hi0
  let r := -2*u.re
  have hp : 0 < r := lt_of_lt_of_le (abs_pos.mpr hi0) he
  constructor
  · have ht := endpoint_error b c hr
    have hc : (val a b c u).re - (mid a b c true : ℝ) =
        -(((b : ℝ)*r + c*r^2) - ((b : ℝ)*lo + c*(lo : ℝ)^2)) / 2 := by
      rw [val_re,hs]
      simp only [mid,ite_true]
      push_cast
      unfold r
      ring
    rw [hc,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold r
    exact le_trans (div_le_self (abs_nonneg _) (by norm_num)) ht
  · have ht := endpoint_error b (-c) (r:=r) hr
    rw [show eps b (-c) = eps b c by simp [eps]] at ht
    simp only [Rat.cast_neg,neg_mul,← sub_eq_add_neg] at ht
    calc
      |(val a b c u).im| = |u.im * ((b : ℝ) - c*r)| := by rw [val_im]; congr 1; unfold r; ring
      _ ≤ |r * ((b : ℝ) - c*r)| := by
        rw [abs_mul,abs_mul,abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ = |((b : ℝ)*lo - c*(lo : ℝ)^2) +
          (((b : ℝ)*r - c*r^2) - ((b : ℝ)*lo - c*(lo : ℝ)^2))| := by congr 1; ring
      _ ≤ _ := by
        apply le_trans (abs_add_le _ _)
        push_cast
        exact add_le_add le_rfl ht

#print axioms bracket
#print axioms cube_interval
#print axioms endpoint_error
#print axioms real_bound
#print axioms pair_bound

end BBP.I180
end
