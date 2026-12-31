import SharpBasis

/-!
# Formal coefficient arrays for degree-one BBP series

The first coordinate records the primitive radix, the second the rational
exponent. The coefficient at index r = L n + j (r ≥ 1) is D⁻ⁿ Aⱼ / r.
We keep the normalization in A. All coordinates outside the grid are zero.
-/
noncomputable section
namespace BBP.Formal94
open BBP.Transform

abbrev Series := ℚ × ℚ → ℚ

def grid (c : ℚ) (b L : ℕ) (n : ℕ) : ℚ × ℚ :=
  (c, (2 * (b : ℚ) / (L : ℚ)) * ((n+1 : ℕ) : ℚ))

def germ (c : ℚ) (b : ℕ) (D : ℚ) (L : ℕ) (A : ℕ → ℚ) : Series :=
  Function.extend (grid c b L)
    (fun n => pack D L A (n+1) / ((n+1 : ℕ) : ℚ)) 0

theorem grid_inj (c : ℚ) {b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    Function.Injective (grid c b L) := by
  intro i j e
  have h := congrArg Prod.snd e
  simp only [grid] at h
  have hn : 2 * (b : ℚ) / (L : ℚ) ≠ 0 := by positivity
  have he : i + 1 = j + 1 := by exact_mod_cast mul_left_cancel₀ hn h
  exact Nat.add_right_cancel he

theorem germ_grid (c : ℚ) {b : ℕ} (D : ℚ) {L : ℕ} (A : ℕ → ℚ)
    (hb : 0 < b) (hL : 0 < L) (n : ℕ) :
    germ c b D L A (grid c b L n) =
      pack D L A (n+1) / ((n+1 : ℕ) : ℚ) :=
  (grid_inj c hb hL).extend_apply _ _ _

theorem germ_off (c : ℚ) (b : ℕ) (D : ℚ) (L : ℕ) (A : ℕ → ℚ)
    (z : ℚ × ℚ) (hz : z ∉ Set.range (grid c b L)) :
    germ c b D L A z = 0 :=
  Function.extend_apply' _ _ z hz

theorem germ_at (c : ℚ) {b : ℕ} (D : ℚ) {L : ℕ} (A : ℕ → ℚ)
    (hb : 0 < b) (hL : 0 < L) (n j : ℕ) (hj : j ∈ Finset.Icc 1 L) :
    germ c b D L A (grid c b L (L*n+j-1)) =
      (D⁻¹)^n * A j / ((L*n+j : ℕ) : ℚ) := by
  have hj1 := (Finset.mem_Icc.mp hj).1
  rw [germ_grid c D A hb hL, Nat.sub_add_cancel (by omega : 1 ≤ L*n+j),
    pack_at D L A n j hj]

#print axioms grid_inj
#print axioms germ_at

end BBP.Formal94
end
