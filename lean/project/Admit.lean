import AdmitPhase

/-!
# Necessity in the classification of admissible pairs

The shift first makes the two angles rational multiples of π. Two Taylor
coefficients then suffice for the rationality hypotheses in Niven's theorem.
-/

noncomputable section
namespace BBP.Pairs
open Real

set_option maxHeartbeats 1600000

private theorem rational_angle {x : ℝ} {N : ℕ} (hN : 0 < N)
    (h : cos (N*x) = 1) : ∃ q : ℚ, x = q * π := by
  obtain ⟨n, he⟩ := (cos_eq_one_iff _).mp h
  refine ⟨2 * (n : ℚ) / N, ?_⟩
  push_cast
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

theorem rational_angles {β δ : ℝ} (h : Domain β δ) (ha : Admissible β δ) :
    (∃ q : ℚ, 2*β = q * π) ∧ (∃ q : ℚ, 2*δ = q * π) := by
  obtain ⟨_, N, B, hN, _, hs⟩ := ha
  obtain ⟨_, _, _, hx, hy⟩ := phase_constraints h hs
  obtain ⟨x, e⟩ := rational_angle hN hx
  obtain ⟨y, f⟩ := rational_angle hN hy
  unfold theta at e
  unfold psi at f
  exact ⟨⟨1-x-y, by push_cast; linarith⟩, ⟨y-x, by push_cast; linarith⟩⟩

private theorem twice_sine_sq (β : ℝ) : 2 * sin β ^ 2 = 1 - cos (2*β) := by
  rw [cos_two_mul']
  linarith [sin_sq_add_cos_sq β]

theorem radius_identity {β δ : ℝ} (h : Domain β δ) :
    radius β δ ^ 2 * (cos (2*δ) + 1) = 1 - cos (2*β) := by
  have hd := cos_delta_pos h
  rw [← twice_sine_sq, cos_two_mul, sub_add_cancel, radius]
  field_simp

theorem raw_one {β δ : ℝ} (h : Domain β δ) :
    (β / π)^2 * raw β δ 1 = 1 - cos (2*β) := by
  have hd := cos_delta_pos h
  have hb := h.1
  rw [raw, Nat.cast_one, one_mul, one_mul, pow_one, pow_one,
    sub_neg_eq_add, sub_add_cancel, theta, psi, cos_sub, cos_add, cos_pi_div_two_sub,
    ← twice_sine_sq, radius]
  field_simp
  ring

theorem raw_two {β δ : ℝ} (h : Domain β δ) :
    (β / π)^2 * raw β δ 2 = 2 * (cos (2*β) - 1) * (cos (2*β) + radius β δ ^ 2) := by
  have hb := h.1
  have hc : cos (2 * theta β δ) + cos (2 * psi β δ) =
      -(2 * cos (2*β) * cos (2*δ)) := by
    rw [theta, psi, show 2 * (π/2-β-δ) = (π-2*β) - 2*δ by ring,
      show 2 * (π/2-β+δ) = (π-2*β) + 2*δ by ring, cos_sub, cos_add, cos_pi_sub]
    ring
  have hπ : (β / π)^2 * (π / β)^2 = 1 := by field_simp
  rw [raw, Nat.cast_ofNat, hc, ← mul_assoc, ← mul_assoc, hπ, one_mul]
  linear_combination -2 * cos (2*β) * radius_identity h

/-- Rationality uses just offsets one and two once the angles are known
to be rational multiples of π. -/
theorem rational_cosines {β δ : ℝ} (h : Domain β δ) (ha : Admissible β δ) :
    (∃ v : ℚ, cos (2*β) = v) ∧ (∃ q : ℚ, radius β δ ^ 2 = q) ∧
    (∃ w : ℚ, cos (2*δ) = w) := by
  obtain ⟨t, ht⟩ := (rational_angles h ha).1
  obtain ⟨a, ea⟩ := ha.1 1 (by decide)
  obtain ⟨b, eb⟩ := ha.1 2 (by decide)
  let s : ℚ := (t/2)^2
  have hβ : β / π = (t:ℝ)/2 := by
    field_simp
    linarith
  have hs : (β / π)^2 = (s : ℝ) := by rw [hβ]; simp [s]
  have h₁ := raw_one h
  have h₂ := raw_two h
  rw [hs, ea] at h₁
  rw [hs, eb] at h₂
  let v : ℚ := 1-s*a
  have hv : cos (2*β) = (v:ℝ) := by
    unfold v
    push_cast
    linarith
  have hlt : cos (2*β) < 1 := by
    have hp := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1,pi_pos])
    linarith [twice_sine_sq β, sq_pos_of_pos hp]
  have hne : 2 * ((v:ℝ)-1) ≠ 0 := by linarith
  let q : ℚ := s*b/(2*(v-1)) - v
  have hq : radius β δ ^ 2 = (q:ℝ) := by
    unfold q
    push_cast
    rw [eq_sub_iff_add_eq, eq_div_iff hne, mul_comm]
    rw [hv] at h₂
    rw [add_comm (radius β δ ^ 2)]
    exact h₂.symm
  refine ⟨⟨v,hv⟩,⟨q,hq⟩,⟨(1-v)/q-1,?_⟩⟩
  have hpos : 0 < (q:ℝ) := hq ▸ sq_pos_of_pos (radius_pos h)
  push_cast
  rw [eq_sub_iff_add_eq, eq_div_iff hpos.ne', mul_comm, ← hq, ← hv]
  exact radius_identity h

private theorem discrete_angle {x : ℝ} (hx : 0 ≤ x) (hx' : x < π/2)
    (hr : ∃ q : ℚ, 2*x = q * π) (hc : ∃ q : ℚ, cos (2*x) = q) :
    x = 0 ∨ x = π/6 ∨ x = π/4 ∨ x = π/3 := by
  have he := niven_angle_eq hr hc ⟨by linarith, by linarith⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with e|e|e|e|e
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exfalso
    linarith

/-- There are no other admissible angle pairs. -/
theorem six_of_admissible {β δ : ℝ} (h : Domain β δ) (a : Admissible β δ) :
    Six β δ := by
  obtain ⟨b,d⟩ := rational_angles h a
  obtain ⟨v,_,w⟩ := rational_cosines h a
  obtain ⟨p,q,r,s⟩ := h
  have hb := discrete_angle p.le q b v
  have hd := discrete_angle r (by linarith) d w
  clear a b d v w
  rcases hb with hb|hb|hb|hb <;> rcases hd with hd|hd|hd|hd <;>
    first | (exfalso; linarith [pi_pos]) | simp [Six, hb, hd]

#print axioms rational_angles
#print axioms raw_one
#print axioms raw_two
#print axioms rational_cosines
#print axioms six_of_admissible

end BBP.Pairs
end
