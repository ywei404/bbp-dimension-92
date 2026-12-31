import Germ

/-!
# Zero padding preserves a formal degree-one series

On the old grid, dilation multiplies both the normalized numerator and
the denominator by m. On the other grid points every coefficient vanishes.
The argument works for arbitrary rational coefficients.
-/

noncomputable section
namespace BBP.Formal94
open BBP.Transform

private theorem pad_grid (c : ℚ) (b : ℕ) {L m : ℕ} (hm : 0 < m) (hL : 0 < L)
    (j : ℕ) (hj : 0 < j) :
    grid c b (m * L) (m * j - 1) = grid c b L (j - 1) := by
  simp only [grid, Nat.sub_add_cancel (show 1 ≤ m * j from Nat.mul_pos hm hj),
    Nat.sub_add_cancel (show 1 ≤ j from hj), Nat.cast_mul, Prod.mk.injEq, true_and]
  field_simp

private theorem pad_on (c : ℚ) {b : ℕ} (D : ℚ) {L m : ℕ} (A : ℕ → ℚ)
    (hb : 0 < b) (hL : 0 < L) (hm : 0 < m) (i : ℕ) :
    germ c b D (m * L) (pad 1 m A) (grid c b L i) =
      germ c b D L A (grid c b L i) := by
  let n := i / L
  let j := i % L + 1
  have hj : j ∈ Finset.Icc 1 L :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.mod_lt i hL⟩
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hv : m * j ∈ Finset.Icc 1 (m * L) :=
    Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hj1, Nat.mul_le_mul_left m hjL⟩
  have e : L * n + j = i + 1 := by
    unfold n j
    rw [← Nat.add_assoc, Nat.div_add_mod]
  have hpos : 0 < L * n + j := by omega
  have hp := germ_at c D (pad 1 m A) hb (Nat.mul_pos hm hL) n (m * j) hv
  rw [mul_assoc m L n, ← mul_add, pad_grid c b hm hL _ hpos,
    pad_at 1 hm A, pow_one, Nat.cast_mul] at hp
  have hq := germ_at c D A hb hL n j hj
  have hi : L * n + j - 1 = i := by omega
  rw [hi] at hp hq
  rw [hp, hq, ← mul_left_comm, mul_div_mul_left _ _ (by positivity : (m : ℚ) ≠ 0)]

/-- Padding by a positive integer leaves the coefficient at every exponent
in every radix component unchanged. -/
theorem germ_pad (c : ℚ) {b : ℕ} (D : ℚ) {L m : ℕ} (A : ℕ → ℚ)
    (hb : 0 < b) (hL : 0 < L) (hm : 0 < m) :
    germ c b D (m * L) (pad 1 m A) = germ c b D L A := by
  funext z
  by_cases hz : z ∈ Set.range (grid c b L)
  · obtain ⟨i,rfl⟩ := hz
    exact pad_on c D A hb hL hm i
  rw [germ_off c b D L A z hz]
  by_cases hp : z ∈ Set.range (grid c b (m * L))
  · obtain ⟨i,rfl⟩ := hp
    have hmn : ¬ m ∣ i + 1 := by
      rintro ⟨j,hj⟩
      have hpos : 0 < j := Nat.pos_of_ne_zero (by
        intro h
        simp [h] at hj)
      apply hz
      refine ⟨j - 1, ?_⟩
      rw [← pad_grid c b hm hL j hpos, ← hj, Nat.add_sub_cancel]
    have hno : ¬ m ∣ i % (m * L) + 1 := by
      intro hd
      apply hmn
      have hu := dvd_add (dvd_mul_of_dvd_left (dvd_mul_right m L) (i / (m * L))) hd
      rwa [← Nat.add_assoc, Nat.div_add_mod] at hu
    rw [germ_grid c D (pad 1 m A) hb (Nat.mul_pos hm hL)]
    simp [pack, pad, hno]
  · exact germ_off _ _ _ _ _ _ hp

#print axioms germ_pad

end BBP.Formal94
end
