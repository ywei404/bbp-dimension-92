import Mathlib

/-!
The Gaussian logarithm gives R5 and the original BBP identity. Every regrouping
below is a reindexing of a summable family followed by a finite fibre sum.
-/

namespace BBP.Euler

open Real

noncomputable section

def w : ℂ := ⟨1/2, 1/2⟩

lemma inside : ‖w‖ < 1 := by
  have h : ‖w‖ ^ 2 = (1 : ℝ) / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [w]
  nlinarith

lemma phase : (1 - w).arg = -(π / 4) := by
  have hr : 0 < (1 - w).re := by norm_num [w]
  have hn : 1 - w ≠ 0 := by
    intro h
    rw [h] at hr
    simp at hr
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have hm := Complex.arg_mul hn hn ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hp : ((1 - w) * (1 - w)).arg = -(π / 2) := by
    apply Complex.arg_eq_neg_pi_div_two_iff.mpr
    norm_num [w, Complex.mul_re, Complex.mul_im]
  linarith

lemma modulus : 2 * Real.log ‖1 - w‖ = -Real.log 2 := by
  have e : ‖1 - w‖ ^ 2 = (1 : ℝ) / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [w]
  have h := congrArg Real.log e
  rw [Real.log_pow, one_div, Real.log_inv] at h
  norm_num at h
  exact h

def quad : (ℕ × Fin 4) ≃ ℕ where
  toFun p := 4 * p.1 + p.2.val
  invFun n := (n / 4, ⟨n % 4, by omega⟩)
  left_inv := by
    rintro ⟨n, i⟩
    apply Prod.ext
    · dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  right_inv := by intro n; dsimp; omega

def pair : (ℕ × Fin 2) ≃ ℕ where
  toFun p := 2 * p.1 + p.2.val
  invFun n := (n / 2, ⟨n % 2, by omega⟩)
  left_inv := by
    rintro ⟨n, i⟩
    apply Prod.ext
    · dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  right_inv := by intro n; dsimp; omega

lemma four {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun n : ℕ => f (4*n) + f (4*n+1) + f (4*n+2) + f (4*n+3)) s := by
  have he : HasSum (fun p : ℕ × Fin 4 => f (4*p.1 + p.2.val)) s :=
    quad.hasSum_iff.mpr h
  refine he.prod_fiberwise ?_
  intro n
  simpa [Fin.sum_univ_succ, add_assoc] using
    (hasSum_fintype (fun i : Fin 4 => f (4*n+i.val)))

lemma two {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun n : ℕ => f (2*n) + f (2*n+1)) s := by
  have he : HasSum (fun p : ℕ × Fin 2 => f (2*p.1 + p.2.val)) s :=
    pair.hasSum_iff.mpr h
  refine he.prod_fiberwise ?_
  intro n
  simpa [Fin.sum_univ_succ] using
    (hasSum_fintype (fun i : Fin 2 => f (2*n+i.val)))

lemma grouped (f : ℕ → ℝ) (q : ℝ) {s : ℝ}
    (h : HasSum (fun n : ℕ => f (n+1) / ((n:ℝ)+1)) s)
    (hp : ∀ n k : ℕ, f (4*n+k) = q^n * f k) :
    HasSum (fun n : ℕ => q^n * (f 1/(4*(n:ℝ)+1) + f 2/(4*(n:ℝ)+2) +
      f 3/(4*(n:ℝ)+3) + f 4/(4*(n:ℝ)+4))) s := by
  convert four h using 1
  funext n
  simp only [Nat.add_assoc, hp]
  push_cast
  ring

lemma components (L : ℂ →L[ℝ] ℝ) :
    HasSum (fun n : ℕ => L (w^(n+1)) / ((n:ℝ)+1)) (L (-Complex.log (1-w))) := by
  have h := (Complex.hasSum_taylorSeries_neg_log' inside).map L L.continuous
  convert h using 1
  funext n
  change L (w^(n+1)) / ((n:ℝ)+1) = L (w^(n+1) / ((n:ℂ)+1))
  have e : w^(n+1) / ((n:ℂ)+1) = (((n:ℝ)+1)⁻¹) • w^(n+1) := by
    rw [div_eq_mul_inv, mul_comm,
      show ((n:ℂ)+1) = (((n:ℝ)+1 : ℝ) : ℂ) by simp, ← Complex.ofReal_inv]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [e, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma period (L : ℂ →L[ℝ] ℝ) (n k : ℕ) :
    L (w^(4*n+k)) = (-1/4:ℝ)^n * L (w^k) := by
  have e : w^4 = ((-1/4:ℝ) : ℂ) := by
    rw [show w^4 = w*w*w*w by ring]
    apply Complex.ext <;> norm_num [w, Complex.mul_re, Complex.mul_im]
  rw [pow_add, pow_mul, e, ← Complex.ofReal_pow]
  have h : (((-1/4:ℝ)^n : ℝ) : ℂ) * w^k = ((-1/4:ℝ)^n) • w^k := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [h, map_smul, smul_eq_mul]

lemma w2 : w^2 = w*w := by ring
lemma w3 : w^3 = w*w*w := by ring
lemma w4 : w^4 = w*w*w*w := by ring

/-- R5, including the convergence assertion. -/
theorem euler :
    HasSum (fun n : ℕ => (-1/4:ℝ)^n *
      (2/(4*(n:ℝ)+1) + 2/(4*(n:ℝ)+2) + 1/(4*(n:ℝ)+3))) π := by
  have h := (grouped (fun k => Complex.imCLM (w^k)) (-1/4)
    (components Complex.imCLM) (period Complex.imCLM)).mul_left 4
  simp only [Complex.imCLM_apply, Complex.neg_im, Complex.log_im, phase] at h
  rw [show 4 * (-(-(π/4))) = π by ring] at h
  convert h using 1
  funext n
  simp only [w2, w3, w4, pow_one]
  norm_num [w, Complex.mul_re, Complex.mul_im]
  ring

lemma realPart :
    HasSum (fun n : ℕ => (-1/4:ℝ)^n *
      (2/(4*(n:ℝ)+1) - 1/(4*(n:ℝ)+3) - 1/(4*(n:ℝ)+4))) (2 * Real.log 2) := by
  have h := (grouped (fun k => Complex.reCLM (w^k)) (-1/4)
    (components Complex.reCLM) (period Complex.reCLM)).mul_left 4
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at h
  rw [show 4 * (-Real.log ‖1 - w‖) = 2 * Real.log 2 by linarith [modulus]] at h
  convert h using 1
  funext n
  simp only [w2, w3, w4, pow_one]
  norm_num [w, Complex.mul_re, Complex.mul_im]
  ring

lemma twiceLog :
    HasSum (fun n : ℕ => (1/16:ℝ)^n *
      (2/(8*(n:ℝ)+2) + 1/(8*(n:ℝ)+4) + (1/2)/(8*(n:ℝ)+6) +
        (1/4)/(8*(n:ℝ)+8))) (2 * Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1/2) (by norm_num)
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at h
  have hg := (grouped (fun k => (1/2:ℝ)^k) (1/16) h (by
    intro n k
    rw [pow_add, pow_mul]
    norm_num)).mul_left 2
  convert hg using 1
  funext n
  rw [show 8*(n:ℝ)+2 = 2*(4*n+1) by ring,
    show 8*(n:ℝ)+4 = 2*(4*n+2) by ring,
    show 8*(n:ℝ)+6 = 2*(4*n+3) by ring,
    show 8*(n:ℝ)+8 = 2*(4*n+4) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The original BBP formula in base 16. -/
theorem originalBBP :
    HasSum (fun n : ℕ => (1/16:ℝ)^n *
      (4/(8*(n:ℝ)+1) - 2/(8*(n:ℝ)+4) - 1/(8*(n:ℝ)+5) - 1/(8*(n:ℝ)+6))) π := by
  have h := (two (euler.add realPart)).sub twiceLog
  rw [add_sub_cancel_right] at h
  convert h using 1
  funext n
  push_cast
  simp only [pow_succ (-1/4:ℝ) (2*n), pow_mul (-1/4:ℝ) 2 n,
    show (-1/4:ℝ)^2 = 1/16 by norm_num]
  ring

#print axioms euler
#print axioms originalBBP

end
end BBP.Euler