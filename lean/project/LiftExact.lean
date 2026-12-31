import StarIrred
import Regroup
import Padding

/-!
# Exact single lifts and equality of formal series

The coefficient test of §13 agrees with regrouping followed by padding.
Conversely, once the proposed lengths and bases agree, equality of all
formal coefficients implies the exact lift equations on the printed array.
-/
noncomputable section
namespace BBP.Formal94
open BBP.Transform

variable {B D : ℚ} {N L k m : ℕ} {A C : ℕ → ℚ}

/-- An exact single lift is the padded regrouping on the full output interval. -/
theorem ExactSingleLift.array (h : ExactSingleLift B N C D L k m A) :
    ∀ r, r ∈ Finset.Icc 1 N → C r = pad 1 m (pack D L A) r := by
  obtain ⟨hL, _, hm, hn, _, hz, hf⟩ := h
  rw [Nat.mul_comm k m, Nat.mul_assoc] at hn
  intro r hr
  obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
  by_cases hd : m ∣ r
  · obtain ⟨u, rfl⟩ := hd
    have hu : 1 ≤ u := Nat.pos_of_ne_zero (by
      intro e
      simp [e] at hr1)
    rw [hn] at hrN
    have huL := Nat.le_of_mul_le_mul_left hrN hm
    let t := (u - 1) / L
    let j := (u - 1) % L + 1
    have ht : t < k := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
    have hj : 1 ≤ j := Nat.le_add_left _ _
    have hjL : j ≤ L := Nat.mod_lt _ hL
    have he : t * L + j = u := by
      dsimp [t, j]
      rw [Nat.mul_comm _ L, ← Nat.add_assoc, Nat.div_add_mod, Nat.sub_add_cancel hu]
    have hval := hf t j ht hj hjL
    rw [he] at hval
    rw [hval, pad_at 1 hm, pow_one, pack, mul_assoc]
  · rw [hz r hr1 hrN hd, pad, ite_eq_right hd]

/-- The complete lift test preserves all coefficients, including the radix
component and the rational exponent at each offset. -/
theorem germ_exact_lift (c : ℚ) {b : ℕ} (hb : 0 < b)
    (h : ExactSingleLift B N C D L k m A) :
    germ c (k*b) B N C = germ c b D L A := by
  have he := h.array
  obtain ⟨hL, hk, hm, hn, hB, _⟩ := h
  have hN : 0 < N := hn.symm ▸ Nat.mul_pos (Nat.mul_pos hk hm) hL
  rw [germ_congr c (k*b) B hN he, hB, hn, Nat.mul_comm k m, Nat.mul_assoc m k L,
    germ_pad c (D^k) (pack D L A) (Nat.mul_pos hk hb) (Nat.mul_pos hk hL) hm,
    germ_pack c b D L A hk]

/-- Only entries on the legal interval are identifiable from a formal series. -/
theorem array_of_germ_eq (c : ℚ) {b : ℕ} (hb : 0 < b) (hN : 0 < N)
    (he : germ c b B N C = germ c b B N A) :
    ∀ r, r ∈ Finset.Icc 1 N → C r = A r := by
  intro r hr
  have hr0 : (r : ℚ) ≠ 0 := by
    have hr1 := (Finset.mem_Icc.mp hr).1
    positivity
  have h := germ_at c B C hb hN 0 r hr
  rw [he, germ_at c B A hb hN 0 r hr] at h
  simp only [mul_zero, zero_add, pow_zero, one_mul] at h
  exact (div_left_inj₀ hr0).mp h.symm

/-- Once the proposed type data are fixed, the exact array test is equivalent
to equality of the two germs. Evaluating at one point would not suffice. -/
theorem exact_lift_iff_germ_eq (c : ℚ) {b : ℕ} (hb : 0 < b)
    (hL : 0 < L) (hk : 0 < k) (hm : 0 < m)
    (hn : N = k * m * L) (hB : B = D ^ k) :
    ExactSingleLift B N C D L k m A ↔ germ c (k*b) B N C = germ c b D L A := by
  refine ⟨germ_exact_lift c hb, ?_⟩
  intro he
  refine ⟨hL, hk, hm, hn, hB, ?_⟩
  rw [Nat.mul_comm k m, Nat.mul_assoc] at hn
  have hN : 0 < N := hn.symm ▸ Nat.mul_pos hm (Nat.mul_pos hk hL)
  have hp : germ c (k*b) B N C = germ c (k*b) B N (pad 1 m (pack D L A)) := by
    rw [he, hB, hn, germ_pad c (D^k) (pack D L A)
      (Nat.mul_pos hk hb) (Nat.mul_pos hk hL) hm, germ_pack c b D L A hk]
  have ha := array_of_germ_eq c (Nat.mul_pos hk hb) hN hp
  constructor
  · intro r hr1 hrN hd
    rw [ha r (Finset.mem_Icc.mpr ⟨hr1, hrN⟩), pad, ite_eq_right hd]
  · intro t j ht hj hjL
    have hu : t * L + j ≤ k * L := calc
      _ ≤ t * L + L := Nat.add_le_add_left hjL _
      _ = (t + 1) * L := (Nat.succ_mul t L).symm
      _ ≤ _ := Nat.mul_le_mul_right L ht
    have hr : m * (t * L + j) ∈ Finset.Icc 1 N := by
      rw [hn]
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm (by omega), Nat.mul_le_mul_left _ hu⟩
    rw [ha _ hr, pad_at 1 hm, pow_one, Nat.mul_comm t L,
      pack_at D L A t j (Finset.mem_Icc.mpr ⟨hj, hjL⟩), mul_assoc]

#print axioms germ_exact_lift
#print axioms exact_lift_iff_germ_eq

end BBP.Formal94
end
