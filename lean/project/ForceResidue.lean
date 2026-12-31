import ForceCandidates

/-! # Projection onto a single residue before applying the forced factors

The proof uses the verified radical projection, followed by the valuation of
the numerator prime of c. It works for composite d as well. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 BBP.Transform Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {c : ℚ} {p d a j : ℕ} {u T : ℝ}

/-- A one-based representative of 2a modulo d. -/
def offset (d a : ℕ) := (2*a + (d-1)) % d + 1

theorem offset_bounds (hd : 0 < d) (a : ℕ) :
    1 ≤ offset d a ∧ offset d a ≤ d ∧ offset d a % d = 2*a % d := by
  unfold offset
  refine ⟨by omega, Nat.mod_lt _ hd, ?_⟩
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hd, Nat.add_mod_right]

def compressed (d : ℕ) (A : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 (d*24), C (A j) * X^((j-1)/d)

theorem compressed_degree (hd : 0 < d) (A : ℕ → ℚ) :
    (compressed d A).degree < 24 := by
  apply (mem_degreeLT (n:=24)).mp
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  apply mem_degreeLT.mpr
  apply lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
  have h : (i-1)/d < 24 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  exact_mod_cast h

theorem residue_shape (A : ℕ → ℚ)
    (h : ∀ j, 1 ≤ j → A j ≠ 0 → j = offset d a + d*((j-1)/d)) :
    numerator (d*24) A = X^(offset d a) * (compressed d A).comp (X^d) := by
  rw [numerator,compressed,sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_comp,C_comp,pow_comp,X_comp,← pow_mul,mul_left_comm,← pow_add]
  by_cases hj0 : A j = 0
  · simp [hj0]
  · rw [← h j (Finset.mem_Icc.mp hj).1 hj0]

theorem residue_of_rational_ratio (hd : 0 < d) (hc : 1 < c) (hp : p.Prime)
    (hc1 : c.num.natAbs.factorization p = 1) (hc2 : ¬ p ∣ c.den)
    (hu : u ≠ 0) (hu' : u^(2*d) = (c:ℝ))
    (hj : 1 ≤ j) (h : RatReal ((u^2)^j/(u^(2*a))^2)) :
    j = offset d a + d*((j-1)/d) := by
  obtain ⟨q,hq⟩ := h
  have hq0 : q ≠ 0 := by
    rw [← Rat.cast_ne_zero (α:=ℝ),hq]
    exact div_ne_zero (by positivity) (by positivity)
  have he : (q:ℂ)^d * (c:ℂ)^(2*a) = (c:ℂ)^j := by
    have eh : (q:ℝ)^d * (c:ℝ)^(2*a) = (c:ℝ)^j := by
      rw [hq,div_pow, ← hu', ← pow_mul (u^2), Nat.mul_comm j d, pow_mul (u^2),
        ← pow_mul u 2 d, ← pow_mul (u^(2*a)), ← pow_mul u (2*a),
        Nat.mul_comm (2*a), pow_mul u (2*d), div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast congrArg Complex.ofReal eh
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := place_exists p
  have hc0 : c ≠ 0 := by linarith
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc0
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq0
  have hvc : v.v (c:ℂ) = 1 := by
    rw [of_rat hv hc0,hc1,Nat.factorization_eq_zero_of_not_dvd hc2]
    norm_num
  have hx := congrArg v.v he
  rw [v.mul _ _ (pow_ne_zero _ hq') (pow_ne_zero _ hc'), v.power hq', v.power hc',
    v.power hc', of_rat hv hq0, hvc,mul_one,mul_one] at hx
  let r := q.num.natAbs.factorization p
  let s := q.den.factorization p
  have h1 : (d:ℝ)*r + ↑(2*a:ℕ) = (d:ℝ)*s + j := by
    unfold r s
    linarith
  have h2 : d*r + 2*a = d*s + j := by exact_mod_cast h1
  have h3 : d*r + (2*a + (d-1)) = d*(s+1) + (j-1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h4 := congrArg (fun n => n % d) h3
  simp only [Nat.mul_add_mod] at h4
  have h5 := Nat.mod_add_div (j-1) d
  unfold offset
  omega

#print axioms offset_bounds
#print axioms compressed_degree
#print axioms residue_shape
#print axioms residue_of_rational_ratio

end BBP.Forced
end
