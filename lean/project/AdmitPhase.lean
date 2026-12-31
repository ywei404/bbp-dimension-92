import AdmitDefs

/-!
# Recovering both phases from a rational block

Two commuting second-order differences eliminate the trigonometric
terms. Each remaining real frequency has nonzero coefficient. This also
handles the double intersection without a separate Vandermonde matrix.
-/

noncomputable section
namespace BBP.Pairs
open Real

set_option maxHeartbeats 1400000

private def phases (x y : ℝ) (n : ℕ) :=
  cos (n * x) + cos (n * y) - 1 - (-1 : ℝ)^n

private def diff (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  f (n+2) - 2 * cos x * f (n+1) + f n

private def Shift (N : ℕ) (t : ℝ) (f : ℕ → ℝ) :=
  ∀ n, 0 < n → f (n+N) = t * f n

private theorem diff_shift {N : ℕ} {t : ℝ} {f : ℕ → ℝ} (x : ℝ)
    (h : Shift N t f) : Shift N t (diff x f) := by
  intro n hn
  unfold diff
  rw [show n+N+2=n+2+N by omega, show n+N+1=n+1+N by omega,
    h n hn, h (n+1) (by omega), h (n+2) (by omega)]
  ring

private theorem shift_back {N : ℕ} {f : ℕ → ℝ} {x : ℝ}
    (h : Shift N 1 f) (he : diff x f N = diff x f 0) : f N = f 0 := by
  unfold diff at he
  rw [Nat.add_comm N 2, Nat.add_comm N 1, h 2 (by decide), h 1 (by decide),
    Nat.zero_add, Nat.zero_add, one_mul, one_mul] at he
  exact add_left_cancel he

private theorem cosine_step (x : ℝ) (n : ℕ) :
    cos ((↑(n+2 : ℕ)) * x) =
      2 * cos x * cos ((↑(n+1 : ℕ)) * x) - cos (n*x) := by
  rw [eq_sub_iff_add_eq, cos_add_cos]
  push_cast
  rw [show (((n : ℝ) + 2)*x + n*x)/2 = (n+1)*x by ring,
      show (((n : ℝ) + 2)*x - n*x)/2 = x by ring]
  ring

private theorem first_diff (x y : ℝ) (n : ℕ) :
    diff x (phases x y) n =
      2 * (cos y - cos x) * cos ((↑(n+1 : ℕ))*y)
      - 2 * (1-cos x) - 2 * (1+cos x) * (-1 : ℝ)^n := by
  unfold diff phases
  rw [cosine_step x n, cosine_step y n, pow_add, pow_add]
  ring

private theorem second_diff (x y : ℝ) (n : ℕ) :
    diff y (diff x (phases x y)) n =
      -(4 * (1-cos x) * (1-cos y)) - 4 * (1+cos x) * (1+cos y) * (-1 : ℝ)^n := by
  rw [diff, first_diff, first_diff, first_diff, pow_add, pow_add]
  rw [show n+2+1=n+1+2 by omega, cosine_step y (n+1)]
  ring

private theorem cos_bounds {x : ℝ} (h : 0 < x ∧ x < π) :
    0 < 1 - cos x ∧ 0 < 1 + cos x := by
  have hx : x ∈ Set.Icc 0 π := ⟨h.1.le, h.2.le⟩
  have hi := strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) hx h.1
  have lo := strictAntiOn_cos hx (Set.right_mem_Icc.mpr pi_pos.le) h.2
  rw [cos_zero] at hi
  rw [cos_pi] at lo
  constructor <;> linarith

private theorem shift_frequencies {x y t : ℝ} {N : ℕ}
    (hx : 0 < x ∧ x < π) (hy : 0 < y ∧ y < π) (h : Shift N t (phases x y)) :
    t = 1 ∧ Even N ∧ cos (N*x) = 1 ∧ cos (N*y) = 1 := by
  obtain ⟨a,b⟩ := cos_bounds hx
  obtain ⟨c,d⟩ := cos_bounds hy
  have H := diff_shift y (diff_shift x h)
  have h₁ := H 1 (by decide)
  have h₂ := H 2 (by decide)
  rw [second_diff, second_diff, pow_add] at h₁ h₂
  have ht : (t-1) * (4 * (1-cos x) * (1-cos y)) = 0 := by
    linear_combination h₁/2 + h₂/2
  have hp : 0 < 4 * (1-cos x) * (1-cos y) := by positivity
  have hq : 0 < 4 * (1+cos x) * (1+cos y) := by positivity
  have te := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hp.ne')
  subst t
  have hu : ((-1:ℝ)^N - 1) * (4 * (1+cos x) * (1+cos y)) = 0 := by
    linear_combination h₁
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hq.ne')
  have s : diff y (diff x (phases x y)) N = diff y (diff x (phases x y)) 0 := by
    rw [second_diff, second_diff, he, pow_zero]
  have e := shift_back h (shift_back (diff_shift x h) s)
  simp only [phases, he, Nat.cast_zero, zero_mul, cos_zero, pow_zero] at e
  refine ⟨rfl, (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp he,
    ?_, ?_⟩ <;> linarith [cos_le_one (N*x), cos_le_one (N*y)]

theorem cos_delta_pos {β δ : ℝ} (h : Domain β δ) : 0 < cos δ := by
  obtain ⟨b,_,d,u⟩ := h
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

theorem radius_pos {β δ : ℝ} (h : Domain β δ) : 0 < radius β δ :=
  div_pos (sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1,pi_pos])) (cos_delta_pos h)

/-- A signed geometric shift of the actual coefficients necessarily has
positive base, even length, and complete periods in both angles. -/
theorem phase_constraints {β δ : ℝ} (h : Domain β δ) {N : ℕ} {B : ℚ}
    (hs : ∀ j : ℕ, 0 < j → raw β δ (j+N) = raw β δ j / B) :
    0 < B ∧ (B : ℝ) * radius β δ ^ N = 1 ∧ Even N ∧
    cos (N * theta β δ) = 1 ∧ cos (N * psi β δ) = 1 := by
  have hr := radius_pos h
  have hb := h.1
  have hshift : Shift N ((B : ℝ) * radius β δ ^ N)⁻¹
      (phases (theta β δ) (psi β δ)) := by
    intro n hn
    have e := hs n hn
    change (π / β)^2 * radius β δ ^ (n+N) * phases (theta β δ) (psi β δ) (n+N) =
      (π / β)^2 * radius β δ ^ n * phases (theta β δ) (psi β δ) n / B at e
    rw [pow_add] at e
    apply mul_left_cancel₀ (show (π / β)^2 * radius β δ ^ n * radius β δ ^ N ≠ 0 by positivity)
    rw [mul_assoc ((π / β)^2) (radius β δ ^ n) (radius β δ ^ N), e, mul_inv]
    have hn' : radius β δ ^ N ≠ 0 := by positivity
    field_simp
  have hx : 0 < theta β δ ∧ theta β δ < π := by
    unfold theta
    obtain ⟨_,_,d,u⟩ := h
    constructor <;> linarith [pi_pos]
  have hy : 0 < psi β δ ∧ psi β δ < π := by
    unfold psi
    obtain ⟨_,v,d,u⟩ := h
    constructor <;> linarith [pi_pos]
  obtain ⟨hk, hrest⟩ := shift_frequencies hx hy hshift
  have he := inv_eq_one.mp hk
  have hp : 0 < (B:ℝ) := pos_of_mul_pos_left (he.symm ▸ zero_lt_one) (by positivity : 0 ≤ radius β δ ^ N)
  exact ⟨by exact_mod_cast hp, he, hrest⟩

#print axioms phase_constraints

end BBP.Pairs
end
