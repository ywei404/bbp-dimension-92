import CubicBloch

/-! # A five-term identity including boundary arguments -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex Filter Topology
set_option maxHeartbeats 550000

theorem D_zero : D 0 = 0 := by simp [D,R,li2_zero]

open scoped ComplexConjugate

theorem conjugate {z : ℂ} (h : ‖z‖ ≤ 1) : li2 (conj z) = conj (li2 z) := by
  have hh : HasSum (fun m : ℕ => conj (z^m / (m:ℂ)^2)) (conj (li2 z)) :=
    (closed_sum h).map Complex.conjCLE Complex.conjCLE.continuous
  refine (closed_sum (by simpa using h : ‖conj z‖ ≤ 1)).unique ?_
  refine hh.congr_fun ?_
  intro m
  simp

theorem D_conj {z : ℂ} (h : ‖z‖ ≤ 1) : D (conj z) = -D z := by
  have hl : (log (1-conj z)).im = -(log (1-z)).im := by
    by_cases hn : z=1
    · simp [hn]
    have hs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (right h hn)))
    have ht : (1-z).arg ≠ Real.pi := by linarith [Real.pi_pos]
    rw [show 1-conj z = conj (1-z) by simp, Complex.log_conj _ ht,conj_im]
  rw [D,D,conjugate h,conj_im,hl,R,R,norm_conj]
  ring

theorem D_real (x : ℝ) (hx : |x| ≤ 1) : D (x:ℂ) = 0 := by
  have he := D_conj (z:=(x:ℂ)) (by simpa using hx)
  rw [conj_ofReal] at he
  linarith

private theorem imLi2Series {v : ℂ} (hv : ‖v‖ ≤ 1) :
    HasSum (fun n : ℕ => (v^n).im/(n:ℝ)^2) (li2 v).im := by
  refine ((closed_sum hv).map Complex.imCLM.toLinearMap Complex.imCLM.continuous).congr_fun ?_
  intro n
  change _ = (v^n/(n:ℂ)^2).im
  rw [← ofReal_natCast,← ofReal_pow,div_ofReal_im]

theorem duplicate (z7 : ℂ) (z7_inside : ‖z7‖ ≤ 1) :
    (li2 (z7^2)).im = 2*((li2 z7).im + (li2 (-z7)).im) := by
  have hs : ‖z7^2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) z7_inside
  have h := injectDegree (s := 2) (k := 2) (a := fun n => ((z7^2)^n).im)
    (by decide) (imLi2Series hs)
  have hneg := imLi2Series (v := -z7) (by simpa using z7_inside)
  refine h.unique ((((imLi2Series z7_inside).add hneg).mul_left 2).congr_fun ?_)
  intro n
  by_cases e : 2 ∣ n
  · rw [ite_eq_left e, ← pow_mul, Nat.mul_div_cancel' e]
    obtain ⟨k,rfl⟩ := e
    rw [pow_mul (-z7), neg_sq, ← pow_mul]
    push_cast
    ring
  · have eq : (-z7)^n = -z7^n := by
      have em : n = 2*(n/2)+1 := by omega
      rw [em, pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ z7]
      ring
    rw [ite_eq_right e, eq, Complex.neg_im]
    ring

private theorem triple {a b c y : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (ha3 : a^3 = y) (hb3 : b^3 = y) (hc3 : c^3 = y)
    (h1 : a+b+c = 0) (h2 : a^2+b^2+c^2 = 0) :
    (li2 y).im = 3*((li2 a).im + (li2 b).im + (li2 c).im) := by
  have hy : ‖y‖ ≤ 1 := by
    rw [← ha3, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  have h := injectDegree (s := 2) (k := 3) (a := fun n => (y^n).im)
    (by decide) (imLi2Series hy)
  have g := (((imLi2Series ha).add (imLi2Series hb)).add (imLi2Series hc)).mul_left 3
  refine h.unique (g.congr_fun ?_)
  intro n
  have e : a^n+b^n+c^n = if 3 ∣ n then 3*y^(n/3) else 0 := by
    have en : a^n+b^n+c^n = (a^(n%3)+b^(n%3)+c^(n%3))*y^(n/3) := by
      conv_lhs => rw [← Nat.mod_add_div n 3]
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, ha3, hb3, hc3]
      ring
    rw [en]
    by_cases d : 3 ∣ n
    · rw [ite_eq_left d, Nat.mod_eq_zero_of_dvd d]
      norm_num
    · rw [ite_eq_right d]
      rcases show n%3 = 1 ∨ n%3 = 2 by omega with r | r
      · rw [r, pow_one, pow_one, pow_one, h1, zero_mul]
      · rw [r, h2, zero_mul]
  rw [← add_div, ← add_div, ← Complex.add_im, ← Complex.add_im, e]
  split <;> norm_num [Complex.mul_im]
  ring


def κ : ℂ := ⟨Real.sqrt 3/2,1/2⟩
def lam : ℂ := ⟨1/2,Real.sqrt 3/2⟩
def μ : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def ν : ℂ := ⟨-Real.sqrt 3/2,1/2⟩
def G := D I
def H := D lam

theorem sqrt3 : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)

theorem κ_norm : ‖κ‖ = 1 := by
  have h : ‖κ‖^2 = 1 := by rw [Complex.sq_norm,normSq_apply]; unfold κ; dsimp; nlinarith [sqrt3]
  nlinarith [norm_nonneg κ]

theorem lam_norm : ‖lam‖ = 1 := by
  have h : ‖lam‖^2 = 1 := by rw [Complex.sq_norm,normSq_apply]; unfold lam; dsimp; nlinarith [sqrt3]
  nlinarith [norm_nonneg lam]

theorem μ_norm : ‖μ‖ = 1 := by
  have h : ‖μ‖^2 = 1 := by rw [Complex.sq_norm,normSq_apply]; unfold μ; dsimp; nlinarith [sqrt3]
  nlinarith [norm_nonneg μ]

theorem ν_norm : ‖ν‖ = 1 := by
  have h : ‖ν‖^2 = 1 := by rw [Complex.sq_norm,normSq_apply]; unfold ν; dsimp; nlinarith [sqrt3]
  nlinarith [norm_nonneg ν]

theorem unit_value {z : ℂ} (hz : ‖z‖ = 1) : (li2 z).im = D z := by simp [D,R,hz]

theorem μ_eq : D μ = (2/3)*H := by
  have h := duplicate lam lam_norm.le
  have he : lam^2 = μ := by
    apply Complex.ext <;> norm_num [lam,μ,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3]
  have hc : -lam = conj μ := by apply Complex.ext <;> norm_num [lam,μ]
  rw [he,hc,unit_value μ_norm,unit_value lam_norm,unit_value (by rw [norm_conj,μ_norm]),
    D_conj μ_norm.le] at h
  unfold H
  linarith

theorem κ_sub : D κ - D ν = H/2 := by
  have h := duplicate κ κ_norm.le
  have he : κ^2 = lam := by
    apply Complex.ext <;> norm_num [lam,κ,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3]
  have hc : -κ = conj ν := by apply Complex.ext <;> norm_num [κ,ν]; ring
  rw [he,hc,unit_value κ_norm,unit_value lam_norm,unit_value (by rw [norm_conj,ν_norm]),
    D_conj ν_norm.le] at h
  unfold H
  linarith

theorem κ_add : D κ + D ν = 4/3*G := by
  have hκ : κ^3 = I := by
    rw [pow_succ,show κ^2 = lam by
      apply Complex.ext <;> norm_num [lam,κ,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3]]
    apply Complex.ext <;> norm_num [lam,κ,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3]
  have hν : ν^3 = I := by
    rw [show ν = -conj κ by apply Complex.ext <;> norm_num [ν,κ]; ring,
      show (-conj κ)^3 = -conj (κ^3) by rw [map_pow]; ring,hκ,conj_I,neg_neg]
  have h := triple κ_norm.le ν_norm.le (c:=conj I) (by simp) hκ hν
    (by rw [conj_I]; linear_combination (-I)*I_sq)
    (by apply Complex.ext <;> norm_num [κ,ν]; ring)
    (by apply Complex.ext <;> norm_num [κ,ν,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
  rw [unit_value κ_norm,unit_value ν_norm,unit_value norm_I,unit_value (by simp),
    D_conj norm_I.le] at h
  unfold G
  linarith

#print axioms μ_eq
#print axioms κ_sub
#print axioms κ_add
end BBP.Bloch
end
