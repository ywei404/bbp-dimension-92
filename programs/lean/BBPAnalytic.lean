import Mathlib

/-!
Analytic lemmas for the BBP manuscript. The direct application at the end
is the catalogue identity R1. For the general logarithmic filter we keep
the factor N on the series side, avoiding division by N in the statement.
-/

namespace BBP.Analytic

open Real

theorem selectBranch {x y : ℂ} (he : Complex.exp x = Complex.exp y)
    (hi : |(x-y).im| < π) : x = y := by
  have h := abs_lt.mp hi
  have q := Complex.log_exp h.1 h.2.le
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he, Complex.log_one] at q
  exact sub_eq_zero.mp q.symm

theorem reduceExponent {N : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N) (m : ℕ) :
    z ^ m = z ^ (m % N) := by
  calc
    z ^ m = z ^ (m % N + N * (m / N)) :=
      congrArg (fun a : ℕ => z ^ a) (Nat.mod_add_div m N).symm
    _ = z ^ (m % N) := by
      rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]

theorem orthogonality {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : IsPrimitiveRoot z N)
    (m r : ℕ) :
    (∑ j ∈ Finset.range N, (z ^ m / z ^ r) ^ j) =
      if m % N = r % N then (N : ℂ) else 0 := by
  have hr : z ^ r ≠ 0 := pow_ne_zero r (hz.ne_zero hN.ne')
  by_cases e : m % N = r % N
  · have e' : z ^ m = z ^ r := by
      rw [reduceExponent hz m, reduceExponent hz r, e]
    rw [ite_eq_left e, e', div_self hr]
    simp
  · rw [ite_eq_right e]
    have hq : z ^ m / z ^ r ≠ 1 := by
      intro q
      rw [div_eq_iff hr, one_mul, reduceExponent hz m, reduceExponent hz r] at q
      exact e (hz.pow_inj (Nat.mod_lt m hN) (Nat.mod_lt r hN) q)
    have hp (k : ℕ) : (z ^ k) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm k N, pow_mul, hz.pow_eq_one, one_pow]
    have h := geom_sum_mul (z ^ m / z ^ r) N
    rw [div_pow, hp m, hp r, div_one, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hq)

theorem weightedLog {ι : Type} (s : Finset ι) (a x : ι → ℂ)
    (h : ∀ j, ‖x j‖ < 1) :
    HasSum (fun m : ℕ => ∑ j ∈ s, a j * (x j ^ m / (m : ℂ)))
      (∑ j ∈ s, a j * (-Complex.log (1 - x j))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasSum_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((Complex.hasSum_taylorSeries_neg_log (h j)).mul_left (a j)).add ih

theorem residueFilter {N : ℕ} (hN : 0 < N) {z t : ℂ} (hz : IsPrimitiveRoot z N)
    (ht : ∀ j : ℕ, ‖t * z ^ j‖ < 1) (r : ℕ) :
    HasSum (fun m : ℕ => if m % N = r % N then (N : ℂ) * (t ^ m / (m : ℂ)) else 0)
      (∑ j ∈ Finset.range N, ((z ^ r) ^ j)⁻¹ * (-Complex.log (1 - t * z ^ j))) := by
  have h := weightedLog (Finset.range N) (fun j => ((z ^ r) ^ j)⁻¹)
    (fun j => t * z ^ j) ht
  have e : (fun m : ℕ => ∑ j ∈ Finset.range N,
      ((z ^ r) ^ j)⁻¹ * ((t * z ^ j) ^ m / (m : ℂ))) =
      (fun m : ℕ => if m % N = r % N then (N : ℂ) * (t ^ m / (m : ℂ)) else 0) := by
    funext m
    calc
      _ = ∑ j ∈ Finset.range N, (z ^ m / z ^ r) ^ j * (t ^ m / (m : ℂ)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        have eqpow : (z ^ j) ^ m = (z ^ m) ^ j := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm j m]
        rw [mul_pow, eqpow, div_pow]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [← Finset.sum_mul, orthogonality hN hz m r]
        split <;> simp
  rw [← e]
  exact h

-- Rational quasi-periods are allowed. The identity applies even when
-- neighbouring blocks change sign or grow in coefficient magnitude.
theorem geometricBlock (b : ℕ → ℂ) (x ρ : ℂ) (N : ℕ)
    (h : ∀ m, b (m + N) = ρ * b m) (r n : ℕ) :
    b (N * n + r) * x ^ (N * n + r) =
      (ρ * x ^ N) ^ n * (b r * x ^ r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show N * (n + 1) + r = N * n + r + N by ring, h, pow_add, pow_succ]
    calc
      _ = (ρ * x ^ N) * (b (N * n + r) * x ^ (N * n + r)) := by ring
      _ = _ := by rw [ih]; ring

-- R1, including convergence of the actual infinite series.
theorem madhava :
    HasSum (fun n : ℕ => 6 * (-1 / 3 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      (Real.sqrt 3 * π) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 3 := by nlinarith
  have hn : ‖(Real.sqrt 3)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← one_div]
    exact (div_lt_iff₀ hs).2 (by simpa using h1)
  have series := (Real.hasSum_arctan hn).mul_left (6 * Real.sqrt 3)
  have terms : (fun n : ℕ => 6 * Real.sqrt 3 *
      ((-1 : ℝ) ^ n * ((Real.sqrt 3)⁻¹) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ))) =
      (fun n : ℕ => 6 * (-1 / 3 : ℝ) ^ n / (2 * (n : ℝ) + 1)) := by
    funext n
    rw [pow_succ, pow_mul, inv_pow, hs2, div_pow]
    push_cast
    field_simp [hs.ne']
    ring_nf
    rw [← mul_pow]
    norm_num
  rw [← terms, show Real.sqrt 3 * π = 6 * Real.sqrt 3 * arctan ((Real.sqrt 3)⁻¹) by
    rw [Real.arctan_inv_sqrt_three]
    ring]
  exact series

#print axioms selectBranch
#print axioms reduceExponent
#print axioms orthogonality
#print axioms weightedLog
#print axioms residueFilter
#print axioms geometricBlock
#print axioms madhava


-- Reindex the filtered logarithm. At r = N the omitted term m = 0
-- contributes zero, so the first retained index is N.
theorem column {N : ℕ} (hN : 0 < N) {z t : ℂ} (hz : IsPrimitiveRoot z N)
    (ht : ∀ j : ℕ, ‖t * z ^ j‖ < 1) (ht0 : t ≠ 0)
    {r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    HasSum (fun n : ℕ => (t ^ N) ^ n / ((N * n + r : ℕ) : ℂ))
      ((1 / ((N : ℂ) * t ^ r)) *
        ∑ j ∈ Finset.range N, ((z ^ r) ^ j)⁻¹ * (-Complex.log (1 - t * z ^ j))) := by
  let g : ℕ → ℕ := fun n => N * n + r
  have hg : Function.Injective g := by
    intro n m h
    exact Nat.eq_of_mul_eq_mul_left hN (Nat.add_right_cancel h)
  let f : ℕ → ℂ := fun m => if m % N = r % N then (N : ℂ) * (t ^ m / (m : ℂ)) else 0
  have hf : ∀ m ∉ Set.range g, f m = 0 := by
    intro m hm
    dsimp [f]
    split
    next e =>
      by_cases hzero : m = 0
      · simp [hzero]
      exfalso
      apply hm
      rcases hrN.eq_or_lt with h | h
      · subst r
        rw [Nat.mod_self] at e
        obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero e
        cases k with
        | zero => simp_all
        | succ k => exact ⟨k, by simp [g, hk, Nat.mul_succ]⟩
      · refine ⟨m / N, ?_⟩
        have H := Nat.mod_add_div m N
        rw [e, Nat.mod_eq_of_lt h, Nat.add_comm] at H
        exact H
    next => rfl
  have H := (hg.hasSum_iff hf).mpr (residueFilter hN hz ht r)
  refine (H.mul_left (1 / ((N : ℂ) * t ^ r))).congr_fun ?_
  intro n
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmod : (N * n + r) % N = r % N := by simp [Nat.add_mod]
  simp only [Function.comp_apply, f, g, hmod, ite_true, pow_add, pow_mul]
  field_simp

theorem bbpSeries {N : ℕ} (hN : 0 < N) {z t : ℂ} (hz : IsPrimitiveRoot z N)
    (ht : ∀ j : ℕ, ‖t * z ^ j‖ < 1) (ht0 : t ≠ 0)
    (A : ℕ → ℂ) :
    HasSum (fun n : ℕ => (t ^ N) ^ n *
        ∑ r ∈ Finset.Icc 1 N, A r / ((N * n + r : ℕ) : ℂ))
      (∑ r ∈ Finset.Icc 1 N, A r * ((1 / ((N : ℂ) * t ^ r)) *
        ∑ j ∈ Finset.range N, ((z ^ r) ^ j)⁻¹ * (-Complex.log (1 - t * z ^ j)))) := by
  have H := hasSum_sum (s := Finset.Icc 1 N) (fun r hr =>
    (column hN hz ht ht0 (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).mul_left (A r))
  refine H.congr_fun ?_
  intro n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  ring

#print axioms column
#print axioms bbpSeries


-- Each certificate consists of a finite product and an integer lift.
theorem liftProduct {N : ℕ} (δ : ℕ → ℂ) (e : ℕ → ℤ) (m : ℤ)
    (hd : ∀ j ∈ Finset.range N, δ j ≠ 0)
    (hp : (∏ j ∈ Finset.range N, δ j ^ e j) = (-1 : ℂ) ^ m)
    (hl : |((∑ j ∈ Finset.range N, (e j : ℂ) * Complex.log (δ j)) -
      (m : ℂ) * (π * Complex.I)).im| < π) :
    (∑ j ∈ Finset.range N, (e j : ℂ) * Complex.log (δ j)) =
      (m : ℂ) * (π * Complex.I) := by
  apply selectBranch _ hl
  rw [Complex.exp_sum, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, ← hp]
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Complex.exp_intCast_mul, Complex.exp_log (hd j hj)]

-- Reduction to finite, independently checkable hypotheses. No assumption
-- of linear independence is needed in the sufficient direction.
theorem certifiedSum {N : ℕ} (hN : 0 < N) {z t : ℂ} (hz : IsPrimitiveRoot z N)
    (ht : ∀ j : ℕ, ‖t * z ^ j‖ < 1) (ht0 : t ≠ 0)
    (A : ℕ → ℂ) {ι : Type} (s : Finset ι) (w : ι → ℂ)
    (e : ι → ℕ → ℤ) (m : ι → ℤ) (δ : ℕ → ℂ)
    (hd : ∀ j, δ j = 1 - t * z ^ j)
    (hw : ∀ j ∈ Finset.range N,
      (∑ r ∈ Finset.Icc 1 N, -(A r * (1 / ((N : ℂ) * t ^ r)) * ((z ^ r) ^ j)⁻¹)) =
      ∑ k ∈ s, w k * (e k j : ℂ))
    (hp : ∀ k ∈ s, (∏ j ∈ Finset.range N, δ j ^ e k j) = (-1 : ℂ) ^ m k)
    (hl : ∀ k ∈ s, |((∑ j ∈ Finset.range N, (e k j : ℂ) * Complex.log (δ j)) -
      (m k : ℂ) * (π * Complex.I)).im| < π) :
    HasSum (fun n : ℕ => (t ^ N) ^ n *
        ∑ r ∈ Finset.Icc 1 N, A r / ((N * n + r : ℕ) : ℂ))
      ((∑ k ∈ s, w k * (m k : ℂ)) * (π * Complex.I)) := by
  have hn : ∀ j ∈ Finset.range N, δ j ≠ 0 := by
    intro j _ h
    rw [hd j, sub_eq_zero] at h
    have ht' := ht j
    rw [← h, norm_one] at ht'
    exact (lt_irrefl _ ht')
  have hc := bbpSeries hN hz ht ht0 A
  convert hc using 1
  rw [Finset.sum_mul]
  calc
    _ = ∑ k ∈ s, w k * ∑ j ∈ Finset.range N, (e k j : ℂ) * Complex.log (δ j) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [liftProduct δ (e k) (m k) hn (hp k hk) (hl k hk), mul_assoc]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 N)]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [← hw j hj, hd j, Finset.sum_mul]
      simp only [Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]

#print axioms liftProduct
#print axioms certifiedSum

end BBP.Analytic