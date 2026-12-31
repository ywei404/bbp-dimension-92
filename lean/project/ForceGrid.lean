import ForcePlace

/-! # A unique active endpoint and the coordinate test of Section 6 -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 Polynomial
set_option maxHeartbeats 1000000

variable {p N d L : ℕ} {B : ℚ} {v : LocalValue} {f H : ℚ[X]} {z t : ℂ}

def node (t z : ℂ) (j : Fin N) : ℂ := t * z^j.val

theorem node_pow (hz : IsPrimitiveRoot z N) (ht : t^N = (B:ℂ)⁻¹)
    (j : Fin N) : node t z j ^ N = (B:ℂ)⁻¹ := by
  unfold node
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, mul_one, ht]

theorem node_onto (hN : 0 < N) (hB : (B:ℂ) ≠ 0)
    (hz : IsPrimitiveRoot z N) (ht : t^N = (B:ℂ)⁻¹)
    {a : ℂ} (ha : a^N = (B:ℂ)) : ∃ j : Fin N, node t z j = a⁻¹ := by
  have : NeZero N := ⟨hN.ne'⟩
  have h0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hN.ne'] at ht
    exact inv_ne_zero hB ht.symm
  have h : (a⁻¹/t)^N = 1 := by
    rw [div_pow, inv_pow, ha, ht, div_self (inv_ne_zero hB)]
  obtain ⟨i,hi,he⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨⟨i,hi⟩,show t * z^i = a⁻¹ by rw [he,mul_div_cancel₀ _ h0]⟩

private theorem root_is_unit {a b : ℂ} (hN : 0 < N)
    (hb : b ≠ 0) (hu : v.v b = 0) (he : a^N = b) : a ≠ 0 ∧ v.v a = 0 := by
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_pow hN.ne'] at he
    exact hb he.symm
  have e := congrArg v.v he
  rw [v.power ha,hu] at e
  exact ⟨ha,(mul_eq_zero.mp e).resolve_left (by positivity)⟩

theorem base_ne_zero (hB : 1 < |B|) : (B:ℂ) ≠ 0 := by
  apply Rat.cast_ne_zero.mpr
  intro h
  rw [h,abs_zero] at hB
  norm_num at hB

theorem delta_ne_zero (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) (j : Fin N) : 1 - node t z j ≠ 0 := by
  have hi : ‖node t z j‖ < 1 := (grid_inside hN hB hz ht).2 j.val
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at hi
  exact lt_irrefl _ hi

/-- The same place detects exactly one of the factors 1 − t ζ^j. -/
theorem isolate (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) (hv : v.v N = 0) (hu : v.v (B:ℂ) = 0)
    {a : ℂ} (ha : a^N = (B:ℂ)) (hpos : 0 < v.v (1 - a)) :
    ∃ i : Fin N, node t z i = a⁻¹ ∧ 0 < v.v (1 - node t z i) ∧
      ∀ j : Fin N, j ≠ i → v.v (1 - node t z j) = 0 := by
  have hb := base_ne_zero hB
  obtain ⟨ha0,hau⟩ := root_is_unit hN hb hu ha
  obtain ⟨i,hi⟩ := node_onto hN hb hz ht ha
  have hn (j : Fin N) : node t z j ≠ 0 ∧ v.v (node t z j) = 0 :=
    root_is_unit hN (inv_ne_zero hb) (by rw [v.inv hb,hu,neg_zero]) (node_pow hz ht j)
  have hd := delta_ne_zero hN hB hz ht
  have hs : v.small (1 - node t z i) := by
    rw [hi]
    exact v.inv_close ha0 hau (Or.inr hpos)
  refine ⟨i,hi,hs.resolve_left (hd i),?_⟩
  intro j hji
  refine le_antisymm ?_ (v.nonneg (hn j).1 (sub_ne_zero.mp (hd j)) (hn j).2)
  by_contra! hj
  have eq := v.same_power hN hv (hn j).1 (hn i).1 (hn j).2 (hn i).2 (Or.inr hj) hs
    ((node_pow hz ht j).trans (node_pow hz ht i).symm)
  exact hji (Fin.ext (hz.pow_inj j.isLt i.isLt
    (mul_left_cancel₀ (grid_inside hN hB hz ht).1 eq)))

/-- Rational coordinates on the weights are only required to separate them.
Each coordinate may have its own clearing denominator. -/
def Products (w δ : Fin N → ℂ) : Prop :=
  ∃ (I : Type) (q : I → Fin N → ℚ),
    (∀ i, (∀ k, q k i = 0) → w i = 0) ∧
    ∀ k, ∃ (D : ℕ) (E : Fin N → ℤ) (m : ℤ), 0 < D ∧
      (∀ j, (E j : ℚ) = D * q k j) ∧ (∏ j, δ j ^ E j) = (-1:ℂ)^m

theorem Products.vanish {w δ : Fin N → ℂ} (h : Products w δ)
    (hd : ∀ j, δ j ≠ 0) {i : Fin N} (hi : 0 < v.v (δ i))
    (hrest : ∀ j, j ≠ i → v.v (δ j) = 0) : w i = 0 := by
  obtain ⟨I,q,hsep,hq⟩ := h
  apply hsep
  intro k
  obtain ⟨D,E,m,hD,he,hprod⟩ := hq k
  have hv := congrArg v.v hprod
  rw [v.prod _ _ (fun j _ => zpow_ne_zero _ (hd j)),v.ipow (by norm_num : (-1:ℂ) ≠ 0),
    v.neg,v.one,mul_zero] at hv
  simp only [fun j => v.ipow (hd j) (E j)] at hv
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hrest j hji,mul_zero])
    (by simp)] at hv
  have h0 : E i = 0 := by exact_mod_cast (mul_eq_zero.mp hv).resolve_right hi.ne'
  have hq0 := he i
  rw [h0,Int.cast_zero] at hq0
  exact (mul_eq_zero.mp hq0.symm).resolve_left (by positivity)

#print axioms isolate
#print axioms Products.vanish

end BBP.Forced
end
