import Germ

/-!
# Regrouping and rational linear combinations

The equivalences below are pointwise identities of the entire coefficient
array. They are independent of convergence at the evaluation point.
-/
noncomputable section
namespace BBP.Formal94
open BBP.Transform

theorem pack_twice (D : ℚ) (L k : ℕ) (A : ℕ → ℚ) (n : ℕ) :
    pack (D^k) (k*L) (pack D L A) (n+1) = pack D L A (n+1) := by
  simp only [pack, Nat.add_sub_cancel, Nat.mul_comm k L, Nat.mod_mul_right_mod,
    Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, ← inv_pow, ← pow_mul,
    ← mul_assoc, ← pow_add, Nat.div_add_mod]

theorem grid_pack (c : ℚ) (b L : ℕ) {k : ℕ} (hk : 0 < k) :
    grid c (k*b) (k*L) = grid c b L := by
  funext n
  simp only [grid, Nat.cast_mul]
  rw [show 2 * ((k : ℚ) * b) = k * (2 * b : ℚ) by ring,
    mul_div_mul_left _ _ (by positivity : (k : ℚ) ≠ 0)]

theorem germ_pack (c : ℚ) (b : ℕ) (D : ℚ) (L : ℕ)
    (A : ℕ → ℚ) {k : ℕ} (hk : 0 < k) :
    germ c (k*b) (D^k) (k*L) (pack D L A) = germ c b D L A := by
  unfold germ
  rw [grid_pack c b L hk]
  simp only [pack_twice]

theorem germ_congr (c : ℚ) (b : ℕ) (D : ℚ) {L : ℕ} {A C : ℕ → ℚ}
    (hL : 0 < L) (h : ∀ j, j ∈ Finset.Icc 1 L → A j = C j) :
    germ c b D L A = germ c b D L C := by
  have he : (fun n : ℕ => pack D L A (n+1) / ((n+1 : ℕ) : ℚ)) =
      (fun n : ℕ => pack D L C (n+1) / ((n+1 : ℕ) : ℚ)) := by
    funext n
    simp only [pack, Nat.add_sub_cancel]
    rw [h _ (Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt n hL⟩)]
  unfold germ
  rw [he]

theorem germ_mix (c : ℚ) {b : ℕ} (D : ℚ) {L : ℕ}
    (A C : ℕ → ℚ) (p q : ℚ) (hb : 0 < b) (hL : 0 < L) :
    germ c b D L (fun j => p * A j + q * C j) =
      p • germ c b D L A + q • germ c b D L C := by
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z ∈ Set.range (grid c b L)
  · obtain ⟨n, rfl⟩ := hz
    simp only [germ_grid c D _ hb hL, pack]
    ring
  · simp only [germ_off c b D L _ z hz, mul_zero, add_zero]

theorem germ_pair (c : ℚ) {b : ℕ} (D : ℚ) {L : ℕ} (A C F : ℕ → ℚ)
    (p q : ℚ) (hb : 0 < b) (hL : 0 < L)
    (h : ∀ i : Fin L, F (i.val+1) = p * A (i.val+1) + q * C (i.val+1)) :
    germ c b D L F = p • germ c b D L A + q • germ c b D L C := by
  rw [← germ_mix c D A C p q hb hL]
  apply germ_congr c b D hL
  intro j hj
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  simpa only [Nat.sub_add_cancel h1] using h ⟨j-1, by omega⟩

#print axioms germ_pack
#print axioms germ_pair

end BBP.Formal94
end
