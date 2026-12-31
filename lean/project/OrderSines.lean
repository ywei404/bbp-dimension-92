import SharpBasis

/-! # Positive prime orders in Section 11

The witnesses use exactly the catalogue rows. Independence certifies that
the extracted weight of every row is nonzero. The auxiliary sine-space
lemma uses the first half of the nonzero residues, including the sign
change in reflecting the second half.
-/

noncomputable section
namespace BBP.Prime13
open Real BBP.Full
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- Single-block existence in the one-based convention of Section 11. -/
def Represented (p a : ℕ) : Prop :=
  ∃ W : ℝ, W ∈ sineSpace p ∧ W ≠ 0 ∧
    ∃ (B : ℚ) (N : ℕ) (A : ℕ → ℚ), 1 < |B| ∧ 0 < N ∧
      HasSum (BBP.Transform.term 1 B N A) (target p a W)

theorem represented_of_row {p a : ℕ} {W : ℝ} (i : Fin 92)
    (e : rows i = (2 : ℝ)^((a : ℝ)/p) * W)
    (hw : W ∈ sineSpace p) : Represented p a := by
  have hw0 : W ≠ 0 := by
    intro h
    exact independent92.ne_zero i (by rw [e,h,mul_zero])
  obtain ⟨B,hB⟩ := attainable92 i
  obtain ⟨hb,_,N,hn,A,hs⟩ := BBP.Dimension.block_iff.mp hB
  rw [e] at hs
  exact ⟨W,hw,hw0,B,N,A,hb,hn,hs⟩

private theorem sine_generator (p j : ℕ) (hl : 1 ≤ j) (hu : j ≤ (p-1)/2) :
    sin (2 * π * j / p) ∈ sineSpace p :=
  Submodule.subset_span ⟨j,hl,hu,rfl⟩

theorem sine_residue {p : ℕ} (hp : Odd p) (j : ℕ) :
    sin (2 * π * j / p) ∈ sineSpace p := by
  obtain ⟨k,hk⟩ := hp
  have hp0 : 0 < p := by omega
  have hj := Nat.mod_lt j hp0
  have angle : 2 * π * j / p =
      2 * π * ((j%p : ℕ) : ℝ) / p + ((j/p : ℕ) : ℝ) * (2 * π) := by
    have eq : ((j % p + p * (j / p) : ℕ) : ℝ) = (j : ℝ) :=
      congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div j p)
    push_cast at eq
    conv_lhs => rw [← eq]
    field_simp
  rw [angle, Real.sin_add_nat_mul_two_pi]
  by_cases h : j%p = 0
  · simp [h]
  by_cases h' : j%p ≤ (p-1)/2
  · exact sine_generator p (j%p) (by omega) h'
  have e : 2 * π * ((j%p : ℕ) : ℝ) / p =
      -(2 * π * ((p - j%p : ℕ) : ℝ) / p) + 2 * π := by
    rw [Nat.cast_sub hj.le]
    field_simp
    ring
  rw [e, sin_add_two_pi, sin_neg]
  exact (sineSpace p).neg_mem (sine_generator p (p-j%p) (by omega) (by omega))

theorem weighted_in_sineSpace {p : ℕ} (hp : Odd p) (w : ℕ → ℤ) (r : ℕ) :
    BBP.Stage.W p w r ∈ sineSpace p := by
  apply Submodule.sum_mem
  intro j _
  have h := (sineSpace p).smul_mem (w j : ℚ) (sine_residue hp (r*j))
  simpa only [Rat.smul_def, Rat.cast_intCast, Nat.cast_mul, mul_assoc] using h

private theorem sineScale {p : ℕ} {x : ℝ} (q : ℚ) (h : x ∈ sineSpace p) :
    (q : ℝ) * x ∈ sineSpace p := by
  simpa only [Rat.smul_def] using (sineSpace p).smul_mem q h

theorem sqrt_three_in_space : √3 ∈ sineSpace 3 := by
  have h := sineScale 2 (sine_generator 3 1 (by decide) (by decide))
  norm_num at h
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three,
    show 2 * (√3 / 2) = √3 by ring] at h
  exact h

theorem fifth_large : sin (2*π/5) ∈ sineSpace 5 := by
  simpa using sine_generator 5 1 (by decide) (by decide)

theorem fifth_small : sin (π/5) ∈ sineSpace 5 := by
  have h := sine_generator 5 2 (by decide) (by decide)
  norm_num at h
  rw [show 2 * π * 2 / 5 = π - π / 5 by ring, Real.sin_pi_sub] at h
  exact h

open BBP.Sevens in
private theorem seventh_sine (j : ℕ) (h : 1 ≤ j) (h' : j ≤ 3) :
    s j ∈ sineSpace 7 := by
  have e : zeta ^ j = Complex.exp (((2 * π * j / 7 : ℝ) : ℂ) * Complex.I) := by
    rw [zetaExp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [s, e, Complex.exp_ofReal_mul_I_im]
  simpa only [Nat.cast_ofNat] using sine_generator 7 j h h'

open BBP.Sevens in
theorem seventh_cosecants : cs 1 ∈ sineSpace 7 ∧ cs 2 ∈ sineSpace 7 ∧ cs 3 ∈ sineSpace 7 := by
  have h₁ := seventh_sine 1 (by decide) (by decide)
  have h₂ := seventh_sine 2 (by decide) (by decide)
  have h₃ := seventh_sine 3 (by decide) (by decide)
  have a {x y : ℝ} (h : x ∈ sineSpace 7) (k : y ∈ sineSpace 7) := (sineSpace 7).add_mem h k
  have d {x y : ℝ} (h : x ∈ sineSpace 7) (k : y ∈ sineSpace 7) := (sineSpace 7).sub_mem h k
  rw [c1,c2,c3]
  refine ⟨?_,?_,?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      sineScale (4/7) (a (a h₁ (sineScale 2 h₂)) (sineScale 3 h₃))
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      sineScale (4/7) (a (d (sineScale 3 h₁) h₂) (sineScale 2 h₃))
  · simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] using
      sineScale (4/7) (a (a (sineScale (-2) h₁) (sineScale 3 h₂)) h₃)

#print axioms represented_of_row
#print axioms weighted_in_sineSpace
#print axioms seventh_cosecants

end BBP.Prime13
