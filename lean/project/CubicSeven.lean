import CubicBasis

-- D7Block.lean
/-! The length-twenty signed block of formula 8. The fifth-power
argument is embedded at offsets divisible by five, including the
factor 25 from the squared denominator. -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform

theorem injectDegree {s k : ℕ} (hk : 0 < k) {a : ℕ → ℝ} {y : ℝ}
    (h : HasSum (fun n : ℕ => a n / (n:ℝ)^s) y) :
    HasSum (fun n : ℕ => (if k ∣ n then (k:ℝ)^s * a (n/k) else 0) / (n:ℝ)^s) y := by
  let g : ℕ → ℕ := fun n => k*n
  let f : ℕ → ℝ := fun n => (if k ∣ n then (k:ℝ)^s * a (n/k) else 0) / (n:ℝ)^s
  have hg : Function.Injective g := fun _ _ he => Nat.eq_of_mul_eq_mul_left hk he
  have hf : ∀ n ∉ Set.range g, f n = 0 := by
    intro n hn
    have hd : ¬ k ∣ n := by
      rintro ⟨m,rfl⟩
      exact hn ⟨m,rfl⟩
    simp [f,hd]
  apply (hg.hasSum_iff hf).mp
  refine h.congr_fun ?_
  intro n
  have hne : (k:ℝ)^s ≠ 0 := by positivity
  simp only [Function.comp_apply, f, g, dvd_mul_right, ite_true,
    Nat.mul_div_cancel_left _ hk, Nat.cast_mul, mul_pow, mul_div_mul_left _ _ hne]

theorem reLi2Series {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => (v^n).re/(n:ℝ)^2) (li2 v).re := by
  have h := (li2_sum hv).map Complex.reCLM Complex.reCLM.continuous
  rw [Complex.reCLM_apply] at h
  refine h.congr_fun ?_
  intro n
  simp only [Function.comp_apply, Complex.reCLM_apply, div_eq_mul_inv]
  rw [show ((n:ℂ)^2)⁻¹ = (((n:ℝ)^2)⁻¹ : ℝ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def z7 : ℂ := (1 + Complex.I)/2

theorem z7_inside : ‖z7‖ < 1 := by
  have h : ‖z7‖ ^ 2 = 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [z7, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  nlinarith

namespace Seven

private theorem z4 : z7^4 = -1/4 := by
  have e : z7^2 = Complex.I/2 := by
    unfold z7
    linear_combination (1/4:ℂ) * Complex.I_sq
  rw [show 4 = 2 * 2 by decide, pow_mul, e, div_pow, Complex.I_sq]
  norm_num

private theorem z20 : z7^20 = (((-1024:ℝ)⁻¹ : ℝ):ℂ) := by
  rw [show 20 = 4 * 5 by decide, pow_mul, z4]
  norm_num

private theorem signed_re (j : ℕ) : ((-z7)^j).re = (-1:ℝ)^j * (z7^j).re := by
  rw [show -z7 = ((-1:ℝ):ℂ)*z7 by simp, mul_pow, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def c (j : ℕ) : ℝ :=
  (16/3) * (15 + 10*(-1:ℝ)^j - if 5 ∣ j then 25*(-1:ℝ)^j else 0) * (z7^j).re

private theorem blockSeries :
    HasSum (fun j : ℕ => c j / (j:ℝ)^2)
      (16/3 * (15*(li2 z7).re + 10*(li2 (-z7)).re - (li2 (-z7^5)).re)) := by
  have h₁ := reLi2Series z7_inside
  have h₂ := reLi2Series (v := -z7) (by simpa using z7_inside)
  have h₃ := injectDegree (s := 2) (k := 5) (a := fun m => ((-z7^5)^m).re)
    (by decide) (reLi2Series (v := -z7^5) (by
      rw [norm_neg,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) z7_inside (by decide)))
  refine ((((h₁.mul_left 15).add (h₂.mul_left 10)).sub h₃).mul_left (16/3)).congr_fun ?_
  intro j
  rw [c,signed_re]
  by_cases hj : 5 ∣ j
  · have e : (-z7^5)^(j/5) = (-z7)^j := by
      rw [show -z7^5 = (-z7)^5 by ring, ← pow_mul, Nat.mul_div_cancel' hj]
    rw [ite_eq_left hj, ite_eq_left hj, e, signed_re]
    push_cast
    ring
  · rw [ite_eq_right hj, ite_eq_right hj]
    ring

private theorem period (j : ℕ) : c (j+20) = ((-1024:ℚ):ℝ)⁻¹ * c j := by
  have hd : 5 ∣ j+20 ↔ 5 ∣ j := by omega
  simp only [c,hd]
  rw [pow_add, pow_add, z20, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  norm_num
  ring

private def zRe (j : ℕ) : ℚ := (-1/4:ℚ)^(j/4) *
  (if j%4=0 then 1 else if j%4=1 then 1/2 else if j%4=2 then 0 else -1/4)

private theorem zRe_eq (j : ℕ) : (z7^j).re = (zRe j:ℝ) := by
  have h : z7^j = z7^(j%4) * (((-1/4:ℝ)^(j/4):ℝ):ℂ) := by
    conv_lhs => rw [← Nat.mod_add_div j 4, pow_add, pow_mul, z4]
    push_cast
    rfl
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm, zRe, Rat.cast_mul]
  congr 1
  · push_cast
    rfl
  · generalize he : j%4 = m
    have hm : m < 4 := he ▸ Nat.mod_lt j (by decide : 0 < 4)
    interval_cases m <;>
      norm_num [z7, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]

private def table (j : ℕ) : ℚ :=
  (16/3) * (15 + 10*(-1:ℚ)^j - if 5 ∣ j then 25*(-1:ℚ)^j else 0) * zRe j

private theorem table_ok : ∀ j : Fin 20, table (j.val+1) = d7 (j.val+1) := by
  decide +kernel

private theorem coeff (j : ℕ) (hj : j ∈ Finset.Icc 1 20) : c j = (d7 j:ℝ) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := table_ok ⟨j-1, by omega⟩
  simp only [Nat.sub_add_cancel lo] at e
  rw [← e,c,zRe_eq,table]
  split <;> push_cast <;> rfl

end Seven

theorem d7_block
    (he : 15*(li2 z7).re + 10*(li2 (-z7)).re - (li2 (-z7^5)).re = 3*Real.pi^2/16) :
    HasSum (term 2 (-1024) 20 d7) (Real.pi^2) := by
  have h := Seven.blockSeries
  rw [he, show (16:ℝ)/3 * (3*Real.pi^2/16) = Real.pi^2 by ring] at h
  exact seriesBlock (by decide) (by decide) h Seven.period Seven.coeff

#print axioms injectDegree
#print axioms reLi2Series
#print axioms d7_block
end BBP.Evaluations
end

-- D7Roots.lean
/-! The quadratic and cubic distributions in the proof of D7.
The real parts are enough, so the two distributions are direct
consequences of the power sums of the corresponding roots. -/
noncomputable section
namespace BBP.Evaluations.Seven
open scoped ComplexConjugate

theorem duplicate :
    (li2 (Complex.I/2)).re = 2*((li2 z7).re + (li2 (-z7)).re) := by
  have h2 : z7^2 = Complex.I/2 := by
    unfold z7
    linear_combination (1/4:ℂ) * Complex.I_sq
  have hs : ‖z7^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) z7_inside (by decide)
  have h := injectDegree (s := 2) (k := 2) (a := fun n => ((z7^2)^n).re)
    (by decide) (reLi2Series hs)
  have hneg := reLi2Series (v := -z7) (by simpa using z7_inside)
  rw [← h2]
  refine h.unique ((((reLi2Series z7_inside).add hneg).mul_left 2).congr_fun ?_)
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
    rw [ite_eq_right e, eq, Complex.neg_re]
    ring

private theorem triple {a b c y : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (ha3 : a^3 = y) (hb3 : b^3 = y) (hc3 : c^3 = y)
    (h1 : a+b+c = 0) (h2 : a^2+b^2+c^2 = 0) :
    (li2 y).re = 3*((li2 a).re + (li2 b).re + (li2 c).re) := by
  have hy : ‖y‖ < 1 := by
    rw [← ha3, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha (by decide)
  have h := injectDegree (s := 2) (k := 3) (a := fun n => (y^n).re)
    (by decide) (reLi2Series hy)
  have g := (((reLi2Series ha).add (reLi2Series hb)).add (reLi2Series hc)).mul_left 3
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
  rw [← add_div, ← add_div, ← Complex.add_re, ← Complex.add_re, e]
  split <;> norm_num [Complex.mul_re]
  ring

def u (r : ℝ) : ℂ := ⟨(r+1)/4,(r-1)/4⟩
def v (r : ℝ) : ℂ := ⟨(1-r)/4,(1+r)/4⟩

set_option maxHeartbeats 1200000 in
theorem cubic (r : ℝ) (hr : r^2 = 3) :
    (li2 ((1-Complex.I)/4)).re =
      3*((li2 (u r) + li2 (v r)).re + (li2 (-z7)).re) := by
  have h3 : r^3 = 3*r := by rw [pow_succ, hr]
  have hu : ‖u r‖ < 1 := by
    have h : ‖u r‖ ^ 2 = 1/2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [u]
      nlinarith
    nlinarith
  have hv : ‖v r‖ < 1 := by
    have h : ‖v r‖ ^ 2 = 1/2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [v]
      nlinarith
    nlinarith
  have ha : ‖conj (u r)‖ < 1 := by simpa using hu
  have hconj : (li2 (conj (u r))).re = (li2 (u r)).re := by
    refine (reLi2Series ha).unique ((reLi2Series hu).congr_fun ?_)
    intro j
    rw [← map_pow, Complex.conj_re]
  rw [Complex.add_re, ← hconj]
  refine triple ha hv (by simpa using z7_inside) ?_ ?_ ?_ ?_ ?_
  · apply Complex.ext <;>
      norm_num [u, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im] <;> nlinarith
  · apply Complex.ext <;>
      norm_num [v, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im] <;> nlinarith
  · apply Complex.ext <;>
      norm_num [z7, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im]
  · apply Complex.ext <;>
      norm_num [u, v, z7, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
  · apply Complex.ext <;>
      norm_num [u, v, z7, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem fifth : -z7^5 = (1+Complex.I)/8 := by
  apply Complex.ext <;>
    norm_num [z7, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im]

#print axioms duplicate
#print axioms cubic
#print axioms fifth
end BBP.Evaluations.Seven
end

-- D7Curve.lean
/-! A dilogarithm relation along the segment from zero to i/2.
Both logarithmic identities are lifted inside the principal strip. -/
noncomputable section
namespace BBP.Evaluations
open Real

namespace SevenCurve
private def Y (x : ℂ) : ℂ := x/(2*x-1)
private def F (x : ℂ) : ℂ :=
  li2 (x*Y x) - 2*li2 x - 2*li2 (Y x) -
    Complex.log (1-2*x) * Complex.log (1-2*x) / 2

private lemma rightHalf {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1-x).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hx)

private lemma twoLogs {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Complex.log ((1-x)*(1-y)) = Complex.log (1-x) + Complex.log (1-y) ∧
    Complex.log ((1-x)/(1-y)) = Complex.log (1-x) - Complex.log (1-y) := by
  have xn : 1-x ≠ 0 := by
    intro e
    have h := rightHalf hx
    simp [e] at h
  have yn : 1-y ≠ 0 := by
    intro e
    have h := rightHalf hy
    simp [e] at h
  obtain ⟨ax,bx⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rightHalf hx)))
  obtain ⟨ay,by'⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rightHalf hy)))
  constructor
  · have h : Complex.exp (Complex.log (1-x) + Complex.log (1-y)) = (1-x)*(1-y) := by
      rw [Complex.exp_add, Complex.exp_log xn, Complex.exp_log yn]
    rw [← h]
    apply Complex.log_exp <;> rw [Complex.add_im, Complex.log_im, Complex.log_im] <;> linarith
  · have h : Complex.exp (Complex.log (1-x) - Complex.log (1-y)) = (1-x)/(1-y) := by
      rw [Complex.exp_sub, Complex.exp_log xn, Complex.exp_log yn]
    rw [← h]
    apply Complex.log_exp <;> rw [Complex.sub_im, Complex.log_im, Complex.log_im] <;> linarith

private lemma onCurve (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    let x := Complex.I * (s:ℂ)
    ‖x‖ < 1 ∧ ‖Y x‖ < 1 ∧ ‖x*Y x‖ < 1 ∧ 2*x-1 ≠ 0 ∧ 0 < (1-2*x).re := by
  let x := Complex.I * (s:ℂ)
  have hx : ‖x‖ < 1 := by
    unfold x
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hd : 1 ≤ ‖2*x-1‖ := by
    have h := Complex.re_le_norm (-(2*x-1))
    rw [norm_neg] at h
    exact le_trans (by norm_num [x,Complex.mul_re]) h
  have hy : ‖Y x‖ < 1 := by
    rw [Y,norm_div]
    exact lt_of_le_of_lt (div_le_self (norm_nonneg x) hd) hx
  refine ⟨hx,hy,?_,?_,?_⟩
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.le) hy
  · intro e
    rw [e,norm_zero] at hd
    norm_num at hd
  · norm_num [Complex.mul_re]

set_option maxHeartbeats 1200000 in
private lemma onDisc {x : ℂ} (hx : ‖x‖ < 1) (hy : ‖Y x‖ < 1)
    (hp : ‖x*Y x‖ < 1) (hd : 2*x-1 ≠ 0) (hc : 0 < (1-2*x).re) :
    ContinuousAt F x := by
  have ci : ContinuousAt (fun t : ℂ => t) x := continuousAt_id
  have c1 : ContinuousAt (fun _ : ℂ => (1:ℂ)) x := continuousAt_const
  have c2 : ContinuousAt (fun _ : ℂ => (2:ℂ)) x := continuousAt_const
  have cy : ContinuousAt Y x := ci.div ((c2.mul ci).sub c1) hd
  have cl : ContinuousAt (fun t : ℂ => Complex.log (1-2*t)) x :=
    (c1.sub (c2.mul ci)).clog (Or.inl hc)
  have cxy : ContinuousAt (fun t : ℂ => li2 (t * Y t)) x :=
    (li2_cont hp).comp (f := fun t : ℂ => t * Y t) (ci.mul cy)
  have cly : ContinuousAt (fun t : ℂ => li2 (Y t)) x :=
    (li2_cont hy).comp (f := Y) cy
  exact ((cxy.sub (c2.mul (li2_cont hx))).sub (c2.mul cly)).sub ((cl.mul cl).div_const 2)

set_option maxHeartbeats 1200000 in
private lemma algebra (x d A B : ℂ) (hx : x ≠ 0) (hd : d ≠ 0) :
    -(A+B)/(x*(x/d))*(1*(x/d)+x*((1*d-x*(2*1))/d^2)) - 2*(-A/x) -
    2*(-B/(x/d)*((1*d-x*(2*1))/d^2)) -
    ((-(2*1)/(-d))*(A-B)+(A-B)*(-(2*1)/(-d)))/2 = 0 := by
  field_simp
  ring

set_option maxHeartbeats 1400000 in
private lemma stationary {x : ℂ} (hx : ‖x‖ < 1) (hy : ‖Y x‖ < 1)
    (hp : ‖x*Y x‖ < 1) (hd : 2*x-1 ≠ 0) (hc : 0 < (1-2*x).re)
    (hn : x ≠ 0) : HasDerivAt F 0 x := by
  have yn : Y x ≠ 0 := div_ne_zero hn hd
  have ne : 1-Y x ≠ 0 := by
    intro e
    have h := rightHalf hy
    simp [e] at h
  have hxy : Y x * (2*x-1) = x := div_mul_cancel₀ _ hd
  have prod : 1-x*Y x = (1-x)*(1-Y x) := by
    linear_combination -hxy
  have ratio : 1-2*x = (1-x)/(1-Y x) := by
    rw [eq_div_iff ne]
    linear_combination hxy
  obtain ⟨hadd,hsub⟩ := twoLogs hx hy
  rw [← prod] at hadd
  rw [← ratio] at hsub
  have di := hasDerivAt_id' x
  have dy : HasDerivAt Y ((1*(2*x-1)-x*(2*1))/(2*x-1)^2) x :=
    di.div ((di.const_mul 2).sub_const 1) hd
  have dp := (li2_deriv hp (mul_ne_zero hn yn)).comp x (di.mul dy)
  have dx := li2_deriv hx hn
  have dv := (li2_deriv hy yn).comp x dy
  have dl := (((di.const_mul 2).const_sub 1).clog (Or.inl hc))
  have h := ((dp.sub (dx.const_mul 2)).sub (dv.const_mul 2)).sub ((dl.mul dl).div_const 2)
  convert h using 1
  · rfl
  symm
  rw [hadd,hsub,show 1-2*x = -(2*x-1) by ring]
  exact algebra x (2*x-1) _ _ hn hd

private theorem toHalf : (F (Complex.I/2)).re = 0 := by
  let f : ℝ → ℝ := fun t => (F (Complex.I * (t:ℂ))).re
  have h : f (1/2) = f 0 := by
    apply endpoint (by norm_num)
    · intro t ht
      obtain ⟨hx,hy,hp,hd,hc⟩ := onCurve t ht
      have ct : ContinuousAt (fun s : ℝ => Complex.I * (s:ℂ)) t := by fun_prop
      have cf : ContinuousAt (fun s : ℝ => F (Complex.I * (s:ℂ))) t :=
        (onDisc hx hy hp hd hc).comp (f := fun s : ℝ => Complex.I * (s:ℂ)) ct
      exact (Complex.continuous_re.continuousAt.comp cf).continuousWithinAt
    · intro t ht
      obtain ⟨hx,hy,hp,hd,hc⟩ := onCurve t ⟨ht.1.le,ht.2.le⟩
      have hn : Complex.I * (t:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr ht.1.ne')
      have dt := (stationary hx hy hp hd hc hn).comp (t:ℂ)
        ((hasDerivAt_id' (t:ℂ)).const_mul Complex.I)
      have dr := dt.real_of_complex
      rw [zero_mul, Complex.zero_re] at dr
      exact dr
  unfold f at h
  rw [show Complex.I * (((1/2:ℝ)):ℂ) = Complex.I/2 by push_cast; ring] at h
  simpa [show F 0 = 0 by simp [F,Y,li2_zero]] using h

private theorem logSquare :
    (Complex.log (1-Complex.I) * Complex.log (1-Complex.I) / 2).re =
      (Real.log 2)^2/8 - π^2/32 := by
  have h : 0 < (1-Complex.I).re := by norm_num
  have hn : 1-Complex.I ≠ 0 := by
    intro e
    simp [e] at h
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  have hm := Complex.arg_mul hn hn ⟨by linarith [b.1],by linarith [b.2]⟩
  have hp : ((1-Complex.I)*(1-Complex.I)).arg = -(π/2) := by
    apply Complex.arg_eq_neg_pi_div_two_iff.mpr
    norm_num [Complex.mul_re,Complex.mul_im]
  have ha : (1-Complex.I).arg = -π/4 := by linarith
  have e : ‖1-Complex.I‖ ^ 2 = (2:ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num
  have hr := congrArg Real.log e
  rw [Real.log_pow] at hr
  have hl : Real.log ‖1-Complex.I‖ = Real.log 2/2 := by norm_num at hr; linarith
  norm_num [Complex.div_re, Complex.mul_re, Complex.log_re, Complex.log_im,
    Complex.normSq_apply,ha,hl]
  ring

theorem intermediate :
    (li2 ((1+Complex.I)/8)).re =
      2*(li2 (Complex.I/2)).re + 2*(li2 ((1-Complex.I)/4)).re +
        (Real.log 2)^2/8 - π^2/32 := by
  have hy : Y (Complex.I/2) = (1-Complex.I)/4 := by
    apply Complex.ext <;>
      norm_num [Y,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  have hp : Complex.I/2 * ((1-Complex.I)/4) = (1+Complex.I)/8 := by
    linear_combination (-1/8:ℂ) * Complex.I_sq
  have h := toHalf
  rw [F,hy,hp,show 1-2*(Complex.I/2) = 1-Complex.I by ring,Complex.sub_re,logSquare] at h
  norm_num [Complex.mul_re] at h
  linarith

#print axioms intermediate
end SevenCurve
end BBP.Evaluations
end

-- EulerHalf.lean
/-! Euler reflection along an interior segment. Its two endpoints are
1/2 and (1+i)/2. Subtraction removes the reflection constant, so no
evaluation on the unit circle is required. -/
noncomputable section
namespace BBP.Evaluations
open Real
open scoped ComplexConjugate

theorem li2_conj {z : ℂ} (h : ‖z‖ < 1) : li2 (conj z) = conj (li2 z) := by
  have hh : HasSum (fun m : ℕ => conj (z^m / (m:ℂ)^2)) (conj (li2 z)) :=
    (li2_sum h).map Complex.conjCLE Complex.conjCLE.continuous
  refine (li2_sum (by simpa using h : ‖conj z‖ < 1)).unique ?_
  refine hh.congr_fun ?_
  intro m
  simp only [map_div₀, map_pow, map_natCast]

namespace Reflection

private def E (z : ℂ) :=
  li2 z + li2 (1-z) + Complex.log z * Complex.log (1-z)

private theorem deriv {z : ℂ} (hz : ‖z‖ < 1) (hw : ‖1-z‖ < 1) :
    HasDerivAt E 0 z := by
  have hwre : 0 < (1-z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hz)
  have hzre : 0 < z.re := by
    have h := (Complex.re_le_norm _).trans_lt hw
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  have hnz : z ≠ 0 := by intro h; rw [h] at hzre; exact lt_irrefl _ hzre
  have hnw : 1-z ≠ 0 := by intro h; rw [h] at hwre; exact lt_irrefl _ hwre
  have hs := (hasDerivAt_id' z).const_sub (1:ℂ)
  have hp := (li2_deriv hw hnw).comp z hs
  have hl := ((hasDerivAt_id' z).clog (Or.inl hzre)).mul (hs.clog (Or.inl hwre))
  rw [sub_sub_cancel] at hp
  convert ((li2_deriv hz hnz).add hp).add hl using 1
  · funext w
    rfl
  change (0:ℂ) = -Complex.log (1-z) / z + -Complex.log z / (1-z) * (-1) +
    (1 / z * Complex.log (1-z) + Complex.log z * (-1 / (1-z)))
  simp only [div_eq_mul_inv]
  ring

private def point (t : ℂ) : ℂ := (1+Complex.I*t)/2

private theorem inside (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖point t‖ < 1 ∧ ‖1-point t‖ < 1 := by
  have h : ‖point t‖^2 = 1/4+t^2/4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [point, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    ring
  have he : 1 - point t = conj (point t) := by
    simp only [point, map_div₀, map_add, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [he, Complex.norm_conj]
  have hlt : ‖point t‖ < 1 := by nlinarith [ht.1,ht.2]
  exact ⟨hlt,hlt⟩

private theorem constant :
    (E ((1+Complex.I)/2)).re = (E (1/2)).re := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => (E (point s)).re) 0 t := by
    have h := inside t ht
    have hp : HasDerivAt point (Complex.I/2) (t:ℂ) := by
      unfold point
      simpa using
        ((((hasDerivAt_id' (t:ℂ)).const_mul Complex.I).const_add 1).div_const 2)
    have he := ((deriv h.1 h.2).comp (t:ℂ) hp).real_of_complex
    simpa only [Function.comp_apply, zero_mul, Complex.zero_re] using he
  have hc : ContinuousOn (fun s : ℝ => (E (point s)).re) (Set.Icc 0 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have h := endpoint (show (0:ℝ) < 1 by norm_num) hc
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  simpa [point] using h

private theorem log_modulus {z : ℂ} (h : ‖z‖ ^ 2 = 1/2) :
    (Complex.log z).re = -Real.log 2/2 := by
  rw [Complex.log_re]
  have hh := congrArg Real.log h
  rw [Real.log_pow, one_div, Real.log_inv] at hh
  norm_num at hh
  linarith

private theorem log_product :
    (Complex.log ((1+Complex.I)/2) * Complex.log (1-(1+Complex.I)/2)).re =
      (Real.log 2)^2/4 + π^2/16 := by
  let z := (1+Complex.I)/2
  let w := 1-z
  have hr : 0 < z.re := by norm_num [z,Complex.div_re]
  have hs : 0 < w.re := by norm_num [w,z,Complex.div_re]
  have hn : z ≠ 0 := by intro h; rw [h] at hr; exact lt_irrefl _ hr
  have hm : w ≠ 0 := by intro h; rw [h] at hs; exact lt_irrefl _ hs
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  have ha := Complex.arg_mul hn hn ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb := Complex.arg_mul hm hm ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hp : (z*z).arg = π/2 := by
    apply Complex.arg_eq_pi_div_two_iff.mpr
    norm_num [z,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  have hq : (w*w).arg = -(π/2) := by
    apply Complex.arg_eq_neg_pi_div_two_iff.mpr
    norm_num [w,z,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  have hu : z.arg = π/4 := by linarith
  have hv : w.arg = -π/4 := by linarith
  have hzn : ‖z‖^2 = 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [z,Complex.div_re,Complex.div_im]
  have hwn : ‖w‖^2 = 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [w,z,Complex.div_re,Complex.div_im]
  change (Complex.log z * Complex.log w).re = _
  rw [Complex.mul_re, log_modulus hzn, log_modulus hwn,
    Complex.log_im, Complex.log_im, hu, hv]
  ring

private theorem at_half :
    (E (1/2)).re = 2*(li2 (1/2)).re + (Real.log 2)^2 := by
  have h : Complex.log (1/2) = -(Real.log 2:ℂ) := by
    rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      one_div, Real.log_inv, Complex.ofReal_neg]
  rw [E,show (1:ℂ)-1/2 = 1/2 by norm_num, h]
  simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

private theorem at_gaussian :
    (E ((1+Complex.I)/2)).re = 2*(li2 ((1+Complex.I)/2)).re +
      (Real.log 2)^2/4 + π^2/16 := by
  have hn : ‖(1+Complex.I)/2‖ < 1 := by
    simpa [point] using (inside 1 (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)).1
  have he : 1 - (1+Complex.I)/2 = conj ((1+Complex.I)/2) := by
    simp only [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    ring
  rw [E, Complex.add_re, log_product, Complex.add_re, he, li2_conj hn, Complex.conj_re]
  ring

theorem difference :
    2*(li2 (1/2)).re + (Real.log 2)^2 =
    2*(li2 ((1+Complex.I)/2)).re + (Real.log 2)^2/4 + π^2/16 :=
  at_half.symm.trans (constant.symm.trans at_gaussian)

end Reflection

/-- Combining the interior difference with the paired identity at k=0, t=1
determines the normalization at 1/2. -/
theorem EulerHalf
    (hp : 2*(li2 ((1+Complex.I)/2)).re - (li2 (1/2)).re/2 = π^2/16) :
    (li2 (1/2)).re = π^2/12 - (Real.log 2)^2/2 := by
  linarith [Reflection.difference]

#print axioms li2_conj
#print axioms Reflection.difference
#print axioms EulerHalf
end BBP.Evaluations
end

-- D7Eval.lean
/-! Formula 8 (D7). The angle π/6 selects the pair of cubic roots
needed for the distribution identity. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform

namespace Seven

private theorem angleSix :
    Real.arctan (Real.sqrt 3 / 3) = π/6 := by
  have h : Real.tan (π/6) = Real.sqrt 3 / 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six,
      div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [← h, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem pairSix :
    (li2 (u (Real.sqrt 3)) + li2 (v (Real.sqrt 3))).re - (li2 (1/2)).re/2 =
      π^2/36 := by
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := by unfold r; positivity
  have ha : pt 1 ((r/3:ℝ):ℂ) = u r := by
    rw [pt, div_eq_iff (pnz _)]
    apply Complex.ext <;>
      norm_num [u, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply] <;> nlinarith
  have hb : pt (-1) ((r/3:ℝ):ℂ) = v r := by
    rw [pt, div_eq_iff (pnz _)]
    apply Complex.ext <;>
      norm_num [v, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply] <;> nlinarith
  have hc : rad 1 ((r/3:ℝ):ℂ) = 1/2 := by
    have hq : qpair 1 (r/3) = 1/2 := by
      rw [qpair, div_eq_iff (by positivity)]
      nlinarith
    rw [rad_cast, hq]
    norm_num
  have he := paired 1 (r/3) (by norm_num) (by positivity) (by nlinarith)
  have har : Real.arctan (r/3) = π/6 := angleSix
  rw [ha, hb, hc, har, show (π/6)^2 = π^2/36 by ring] at he
  exact he

theorem evaluation :
    15*(li2 z7).re + 10*(li2 (-z7)).re - (li2 (-z7^5)).re = 3*π^2/16 := by
  have hh := EulerHalf pairedHalf
  have hz : 2*(li2 z7).re - (li2 (1/2)).re/2 = π^2/16 := pairedHalf
  have hc := cubic (Real.sqrt 3) (Real.sq_sqrt (by norm_num))
  rw [fifth]
  linarith only [hh, hz, hc, pairSix, duplicate, SevenCurve.intermediate]

end Seven

theorem d7_sum : HasSum (term 2 (-1024) 20 d7) (π^2) :=
  d7_block Seven.evaluation

#print axioms Seven.pairSix
#print axioms Seven.evaluation
#print axioms d7_sum
end BBP.Evaluations
end

-- D6.lean
/-! Formula D6. The two angle evaluations at π/4 and π/6 have the
same radial term. All three points have twelfth power −1/64, and
their cubes have rational real and imaginary parts. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform Seven

namespace Six

private def c (r : ℝ) (j : ℕ) : ℝ :=
  144/5 * (2*(z7^j).re - ((u r)^j + (v r)^j).re)

private theorem z3 : z7^3 = (-1+Complex.I)/4 := by
  apply Complex.ext <;>
    norm_num [z7, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]

private theorem u3 (r : ℝ) (hr : r^2 = 3) : (u r)^3 = (1+Complex.I)/4 := by
  have h3 : r^3 = 3*r := by rw [pow_succ, hr]
  apply Complex.ext <;>
    norm_num [u, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;> nlinarith

private theorem v3 (r : ℝ) (hr : r^2 = 3) : (v r)^3 = (1-Complex.I)/4 := by
  have h3 : r^3 = 3*r := by rw [pow_succ, hr]
  apply Complex.ext <;>
    norm_num [v, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;> nlinarith

private theorem shift (w : ℂ)
    (hw : w^3 = (-1+Complex.I)/4 ∨ w^3 = (1+Complex.I)/4 ∨ w^3 = (1-Complex.I)/4)
    (j : ℕ) : (w^(j+12)).re = ((-64:ℚ):ℝ)⁻¹ * (w^j).re := by
  have h : w^12 = ((((-64:ℚ):ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [show (12:ℕ) = 3*4 by decide, pow_mul]
    rcases hw with h|h|h <;> rw [h] <;> apply Complex.ext <;>
      norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
  rw [pow_add, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, mul_comm]

private theorem period (r : ℝ) (hr : r^2 = 3) (j : ℕ) :
    c r (j+12) = ((-64:ℚ):ℝ)⁻¹ * c r j := by
  simp only [c, Complex.add_re]
  rw [shift z7 (.inl z3) j, shift (u r) (.inr (.inl (u3 r hr))) j,
    shift (v r) (.inr (.inr (v3 r hr))) j]
  ring

private theorem splitPower (w : ℂ) (j : ℕ) :
    w^j = (w^3)^(j/3) * (if j%3=0 then 1 else if j%3=1 then w else w*w) := by
  conv_lhs => rw [← Nat.mod_add_div j 3, pow_add, pow_mul, mul_comm]
  congr 1
  generalize he : j%3 = m
  have hm : m < 3 := he ▸ Nat.mod_lt j (by decide : 0 < 3)
  interval_cases m <;> norm_num [sq]

set_option maxHeartbeats 3200000 in
private theorem entries (r : ℝ) (hr : r^2 = 3) (j : ℕ) (hj : j ∈ Finset.Icc 1 12) :
    c r j = (coefD6 j : ℝ) := by
  rw [c, splitPower z7 j, splitPower (u r) j, splitPower (v r) j, z3, u3 r hr, v3 r hr]
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;>
    norm_num [coefD6, z7, u, v, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;> nlinarith only [hr]

theorem block (r : ℝ) (hr : r^2 = 3) :
    HasSum (term 2 (-64) 12 coefD6)
      (144/5 * (2*(li2 z7).re - (li2 (u r) + li2 (v r)).re)) := by
  have hu : ‖u r‖ < 1 := by
    have h : ‖u r‖ ^ 2 = 1/2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [u]
      nlinarith
    nlinarith
  have hv : ‖v r‖ < 1 := by
    have h : ‖v r‖ ^ 2 = 1/2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [v]
      nlinarith
    nlinarith
  refine seriesBlock (c := c r) (by decide) (by decide) ?_ (period r hr) (entries r hr)
  rw [Complex.add_re]
  have h := ((reLi2Series z7_inside).mul_left 2).sub ((reLi2Series hu).add (reLi2Series hv))
  refine (h.mul_left (144/5)).congr_fun ?_
  intro j
  simp only [c, Complex.add_re, mul_div_assoc, sub_div, add_div]

end Six

theorem d6_sum : HasSum (term 2 (-64) 12 coefD6) (π^2) := by
  have hh : 2*(li2 z7).re - (li2 (1/2)).re/2 = π^2/16 := pairedHalf
  have he : 144/5 * (2*(li2 z7).re -
      (li2 (u (Real.sqrt 3)) + li2 (v (Real.sqrt 3))).re) = π^2 := by
    linear_combination (144/5)*hh - (144/5)*Seven.pairSix
  rw [← he]
  exact Six.block (Real.sqrt 3) (Real.sq_sqrt (by norm_num))

#print axioms Six.block
#print axioms d6_sum
end BBP.Evaluations
end

-- D5Block.lean
/-! Formula 9 (D5). The power sums of the two intersections are Gaussian
rationals. The quadratic equation gives a common sixth power, so only
the first six traces need to be evaluated. -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform


namespace Pair24

private def T (z w : ℂ) (j : ℕ) := z^j + w^j

private theorem sixth {z w : ℂ} (hs : z+w = 1+Complex.I)
    (hp : z*w = (2/3)*Complex.I) :
    z^6 = (8/27)*Complex.I := by
  have h2 : z^2 = (1+Complex.I)*z - (2/3)*Complex.I := by
    rw [← hs, ← hp]
    ring
  have h3 : z^3 = (4/3)*Complex.I*z + (2/3)*(1-Complex.I) := by
    rw [pow_succ, h2]
    linear_combination (1+Complex.I)*h2 + (z-2/3)*Complex.I_sq
  rw [show z^6 = (z^3)^2 by ring, h3]
  linear_combination (-16/9:ℂ)*h2 + ((16/9)*z^2-(16/9)*z+4/9)*Complex.I_sq

private theorem shift {z w : ℂ} (hs : z+w = 1+Complex.I)
    (hp : z*w = (2/3)*Complex.I) (j : ℕ) :
    T z w j = ((8/27)*Complex.I)^(j/6) * T z w (j%6) := by
  have hz := sixth hs hp
  have hw := sixth ((add_comm w z).trans hs) ((mul_comm w z).trans hp)
  conv_lhs => rw [← Nat.mod_add_div j 6]
  unfold T
  rw [pow_add, pow_add, pow_mul, pow_mul, hz, hw]
  ring

private theorem step {z w : ℂ} (hs : z+w = 1+Complex.I)
    (hp : z*w = (2/3)*Complex.I) (j : ℕ) :
    T z w (j+2) = (1+Complex.I)*T z w (j+1) - (2/3)*Complex.I*T z w j := by
  rw [← hs, ← hp]
  simp only [T, pow_add, pow_one]
  ring

private def radial (j : ℕ) : ℚ := 8 * (2/3)^j

private def traceVec (j : ℕ) : ℚ := coefD5 j + pad 2 2 radial j

set_option maxHeartbeats 3200000 in
private theorem entries {z w : ℂ} (hs : z+w = 1+Complex.I)
    (hp : z*w = (2/3)*Complex.I) (j : ℕ) (hj : j ∈ Finset.Icc 1 24) :
    16*(T z w j).re = (traceVec j : ℝ) := by
  have t0 : T z w 0 = 2 := by norm_num [T]
  have t1 : T z w 1 = 1+Complex.I := by simpa [T] using hs
  have t2 : T z w 2 = (2/3)*Complex.I := by
    rw [step hs hp 0, t1, t0]
    linear_combination Complex.I_sq
  have t3 : T z w 3 = 0 := by
    rw [step hs hp 1, t2, t1]
    ring
  have t4 : T z w 4 = 4/9 := by
    rw [step hs hp 2, t3, t2]
    linear_combination (-4/9:ℂ)*Complex.I_sq
  have t5 : T z w 5 = (4/9)*(1+Complex.I) := by
    rw [step hs hp 3, t4, t3]
    ring
  rw [shift hs hp j]
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> norm_num [traceVec, coefD5, pad, radial, t0, t1, t2, t3, t4, t5,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

private theorem traceSeries {z w : ℂ} (hs : z+w = 1+Complex.I)
    (hp : z*w = (2/3)*Complex.I) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (term 2 (531441/4096) 24 traceVec) (16*(li2 z + li2 w).re) := by
  have h : HasSum (fun j : ℕ => 16*(T z w j).re / (j:ℝ)^2)
      (16*(li2 z + li2 w).re) := by
    rw [Complex.add_re]
    refine (((li2_real_sum hz).add (li2_real_sum hw)).mul_left 16).congr_fun ?_
    intro j
    simp only [T, Complex.add_re, mul_div_assoc, add_div]
  refine seriesBlock (by decide) (by decide) h ?_ (entries hs hp)
  intro j
  have p24 (u : ℂ) (hu : u^6 = (8/27)*Complex.I) :
      u^24 = (((4096/531441:ℝ)):ℂ) := by
    rw [show (24:ℕ) = 6 * (2 * 2) by decide, pow_mul, hu, pow_mul, mul_pow, Complex.I_sq]
    norm_num
  have eq : T z w (j+24) = (((4096/531441:ℝ)):ℂ) * T z w j := by
    unfold T
    rw [pow_add, pow_add, p24 z (sixth hs hp),
      p24 w (sixth ((add_comm w z).trans hs) ((mul_comm w z).trans hp))]
    ring
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  push_cast
  ring

private theorem radialSeries :
    HasSum (term 2 (531441/4096) 24 (pad 2 2 radial)) (8*(li2 (2/3)).re) := by
  apply (pad_iff 2 (531441/4096) 12 radial (show 0 < 2 by decide) _).mpr
  have h : HasSum (fun j : ℕ => 8*(2/3:ℝ)^j / (j:ℝ)^2) (8*(li2 (2/3)).re) := by
    have hq : ‖(2/3:ℂ)‖ < 1 := by
      rw [show (2/3:ℂ) = ((2/3:ℝ):ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    refine ((li2_real_sum hq).mul_left 8).congr_fun ?_
    intro j
    rw [show (2/3:ℂ) = ((2/3:ℝ):ℂ) by norm_num, ← Complex.ofReal_pow,
      Complex.ofReal_re, mul_div_assoc]
  refine seriesBlock (by decide) (by decide) h ?_ ?_
  · intro j
    rw [pow_add]
    push_cast
    ring
  · intro j _
    simp [radial]

theorem block {z w : ℂ} (hs : z+w = 1+Complex.I) (hp : z*w = (2/3)*Complex.I)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (term 2 (531441/4096) 24 coefD5)
      (16*(li2 z + li2 w).re - 8*(li2 (2/3)).re) := by
  refine ((traceSeries hs hp hz hw).sub radialSeries).congr_fun ?_
  intro n
  simp only [term, traceVec, Rat.cast_add, add_div, Finset.sum_add_distrib,
    mul_add, add_sub_cancel_right]

end Pair24

theorem d5_block {z w : ℂ} (hs : z+w = 1+Complex.I) (hp : z*w = (2/3)*Complex.I)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (he : 2*(li2 z + li2 w).re - (li2 (2/3)).re = Real.pi^2/8) :
    HasSum (term 2 (531441/4096) 24 coefD5) (Real.pi^2) := by
  have e : 16*(li2 z + li2 w).re - 8*(li2 (2/3)).re = Real.pi^2 := by
    linear_combination 8*he
  rw [← e]
  exact Pair24.block hs hp hz hw


#print axioms Pair24.block
#print axioms d5_block
end BBP.Evaluations
end

-- RationalPair.lean
/-!
# Rational traces for the first four degree-two rows

If the real part is a and the squared modulus is q, the two rational
coordinates (u,v) of the j-th power in the basis (z,1) satisfy
(u,v) ↦ (2au+v,−qu). This gives both the exact period multiplier
and the initial block without approximating a complex argument.
-/
noncomputable section
namespace BBP.Evaluations.RationalPair
open BBP.Transform Real

def coords (a q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | j+1 => let p := coords a q j
           (2*a*p.1+p.2, -q*p.1)

def value (a q : ℚ) (j : ℕ) : ℚ :=
  (coords a q j).1 * a + (coords a q j).2

theorem power {z : ℂ} {a q : ℚ} (ha : z.re = (a:ℝ)) (hq : ‖z‖^2 = (q:ℝ))
    (j : ℕ) : z^j = ((coords a q j).1:ℂ)*z + ((coords a q j).2:ℂ) := by
  have h : z^2 = 2*(a:ℂ)*z - (q:ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_apply] at hq
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← ha, ← hq]
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  induction j with
  | zero => simp [coords]
  | succ j ih =>
    rw [pow_succ, ih, coords]
    push_cast
    linear_combination ((coords a q j).1:ℂ) * h

theorem realPower {z : ℂ} {a q : ℚ} (ha : z.re = (a:ℝ)) (hq : ‖z‖^2 = (q:ℝ))
    (j : ℕ) : (z^j).re = (value a q j:ℝ) := by
  rw [power ha hq]
  simp [value, Complex.mul_re, ha]

theorem period {z : ℂ} {a q B : ℚ} {L : ℕ}
    (ha : z.re = (a:ℝ)) (hq : ‖z‖^2 = (q:ℝ))
    (he : coords a q L = (0,B⁻¹)) (j : ℕ) :
    (z^(j+L)).re = (B:ℝ)⁻¹ * (z^j).re := by
  rw [pow_add, power ha hq L, he]
  simp [Complex.mul_re, mul_comm]

theorem ptReal (k t : ℝ) : (pt k t).re = t*(k+t)/(1+t^2) := by
  simp [pt, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

def radial (q c : ℚ) (j : ℕ) : ℚ := c / 2 * q^j

theorem radialSeries {q c B : ℚ} {L : ℕ}
    (hl : 0 < L) (hp : q^L = B⁻¹) (hq : ‖(q:ℂ)‖ < 1) :
    HasSum (term 2 B (2*L) (pad 2 2 (radial q c))) ((c:ℝ)/2*(li2 (q:ℂ)).re) := by
  apply (pad_iff 2 B L (radial q c) (show 0 < 2 by decide) _).mpr
  have h : HasSum (fun j : ℕ => (c:ℝ)/2*(q:ℝ)^j / (j:ℝ)^2)
      ((c:ℝ)/2*(li2 (q:ℂ)).re) := by
    refine ((li2_real_sum hq).mul_left ((c:ℝ)/2)).congr_fun ?_
    intro j
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, Complex.ofReal_re, mul_div_assoc]
  refine seriesBlock hl (by decide) h ?_ ?_
  · intro j
    rw [pow_add, show (q:ℝ)^L = (B:ℝ)⁻¹ by exact_mod_cast hp]
    ring
  · intro j _
    simp [radial]

theorem evaluate {B : ℚ} {L : ℕ} {A : ℕ → ℚ} (k t : ℝ) (a b q c : ℚ)
    (hl : 0 < L) (hk : 0 ≤ k) (ht : 0 < t) (hkt : k*t < 1)
    (ha : t*(k+t)/(1+t^2) = (a:ℝ)) (hb : t*(-k+t)/(1+t^2) = (b:ℝ))
    (hq : qpair k t = (q:ℝ)) (hc : (c:ℝ)*(Real.arctan t)^2 = π^2)
    (hz : coords a q (2*L) = (0,B⁻¹)) (hw : coords b q (2*L) = (0,B⁻¹))
    (hp : q^L = B⁻¹)
    (he : ∀ j ∈ Finset.Icc 1 (2*L), c*(value a q j + value b q j) =
      A j + pad 2 2 (radial q c) j) :
    HasSum (term 2 B (2*L) A) (π^2) := by
  have hza := (ptReal k t).trans ha
  have hwb := (ptReal (-k) t).trans hb
  have hzq := (pnorm k t).trans hq
  have hwq : ‖pt (-k) t‖^2 = (q:ℝ) := by rw [pnorm, qpair, neg_sq]; exact hq
  obtain ⟨h1,h2,h3,_⟩ := insidePair hk ht.le hkt
  have hpair := paired k t hk ht hkt
  rw [rad_cast, hq, Complex.ofReal_ratCast] at hpair h3
  let T := fun j => A j + pad 2 2 (radial q c) j
  have hsum : HasSum (term 2 B (2*L) T)
      ((c:ℝ)*(li2 (pt k t) + li2 (pt (-k) t)).re) := by
    have hs : HasSum (fun j : ℕ =>
        (c:ℝ)*(((pt k t)^j).re + ((pt (-k) t)^j).re)/(j:ℝ)^2)
        ((c:ℝ)*(li2 (pt k t) + li2 (pt (-k) t)).re) := by
      rw [Complex.add_re]
      refine (((li2_real_sum h1).add (li2_real_sum h2)).mul_left (c:ℝ)).congr_fun ?_
      intro j
      simp only [mul_div_assoc, add_div]
    refine seriesBlock (by omega) (by decide) hs ?_ ?_
    · intro j
      rw [period hza hzq hz, period hwb hwq hw]
      ring
    · intro j hj
      rw [realPower hza hzq, realPower hwb hwq]
      exact_mod_cast he j hj
  have hd := hsum.sub (radialSeries (c:=c) hl hp h3)
  have hv : (c:ℝ)*(li2 (pt k t) + li2 (pt (-k) t)).re -
      (c:ℝ)/2*(li2 (q:ℂ)).re = π^2 := by
    rw [← hc, ← hpair]
    ring
  rw [hv] at hd
  refine hd.congr_fun ?_
  intro n
  simp only [term, T, Rat.cast_add, add_div, Finset.sum_add_distrib,
    mul_add, add_sub_cancel_right]

#print axioms evaluate
end BBP.Evaluations.RationalPair
end

-- D2.lean
/-! The double intersection at angle π/4. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform RationalPair

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
theorem d2_sum : HasSum (term 2 16 8 coefD2) (π^2) := by
  refine evaluate (L:=4) 0 1 (1/2) (1/2) (1/2) 16 (by decide) le_rfl one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [qpair]) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · rw [Real.arctan_one]
    push_cast
    ring
  · intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide +kernel

#print axioms d2_sum
end BBP.Evaluations
end

-- D8.lean
/-! D8 is the length-120 form of D2. Dilation by three rescales the
coefficients by nine. Grouping five blocks changes the base to 16^5. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
theorem d8_entries : ∀ i : Fin 120,
    coefD8 (i.val+1) = pack 16 24 (pad 2 3 coefD2) (i.val+1) := by
  decide +kernel

theorem d8_sum : HasSum (term 2 1048576 120 coefD8) (π^2) := by
  have h : HasSum (term 2 1048576 120 (pack 16 24 (pad 2 3 coefD2))) (π^2) := by
    rw [show (1048576:ℚ) = 16^5 by norm_num, show (120:ℕ) = 5*24 by decide,
      funext (pack_term 2 16 (by decide : 0 < (24:ℕ)) (pad 2 3 coefD2) 5)]
    apply group_hasSum (by decide : 0 < (5:ℕ))
    exact (pad_iff 2 16 8 coefD2 (by decide : 0 < (3:ℕ)) _).mpr d2_sum
  refine h.congr_fun ?_
  intro n
  unfold term
  apply congrArg (fun z : ℝ => ((↑(1048576 : ℚ):ℝ)⁻¹)^n * z)
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := d8_entries ⟨j-1, by omega⟩
  simp only [Nat.sub_add_cancel lo] at e
  rw [e]

#print axioms d8_entries
#print axioms d8_sum
end BBP.Evaluations
end

-- D134.lean
/-! Rational traces at the sixth and third angles. D1 and D4 have a
double intersection. In D3 the two real parts are 1/2 and 0. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform RationalPair

private theorem sixthAngle : Real.arctan (Real.sqrt 3 / 3) = π/6 := by
  have h : Real.tan (π/6) = Real.sqrt 3 / 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six,
      div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [← h, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private theorem thirdAngle : Real.arctan (Real.sqrt 3) = π/3 := by
  have h : Real.tan (π/3) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  rw [← h, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private theorem thirdSq : (Real.sqrt 3 / 3)^2 = 1/3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

set_option maxRecDepth 8000
set_option maxHeartbeats 3200000

theorem d1_sum : HasSum (term 2 64 6 coefD1) (π^2) := by
  refine evaluate (L:=3) 0 (Real.sqrt 3 / 3) (1/4) (1/4) (1/4) 36
    (by decide) le_rfl (by positivity) (by norm_num) ?_ ?_ ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · rw [zero_add, ← sq, thirdSq]
    norm_num
  · rw [neg_zero, zero_add, ← sq, thirdSq]
    norm_num
  · rw [qpair, thirdSq]
    norm_num
  · rw [sixthAngle]
    push_cast
    ring
  · intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide +kernel

theorem d3_sum : HasSum (term 2 729 12 coefD3) (π^2) := by
  let t := Real.sqrt 3 / 3
  have ht : t^2 = 1/3 := thirdSq
  refine evaluate (L:=6) t t (1/2) 0 (1/3) 36
    (by decide) (by unfold t; positivity) (by unfold t; positivity) (by nlinarith)
    ?_ ?_ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · rw [mul_add, ← sq, ht]
    norm_num
  · simp
  · rw [qpair, ht]
    norm_num
  · unfold t
    rw [sixthAngle]
    push_cast
    ring
  · intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide +kernel

theorem d4_sum : HasSum (term 2 (4096/729) 12 coefD4) (π^2) := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  refine evaluate (L:=6) 0 (Real.sqrt 3) (3/4) (3/4) (3/4) 9
    (by decide) le_rfl (by positivity) (by norm_num) ?_ ?_ ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · rw [zero_add, ← sq, h]
    norm_num
  · rw [neg_zero, zero_add, ← sq, h]
    norm_num
  · rw [qpair, h]
    norm_num
  · rw [thirdAngle]
    push_cast
    ring
  · intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide +kernel

#print axioms d1_sum
#print axioms d3_sum
#print axioms d4_sum
end BBP.Evaluations
end

-- D5.lean
/-! Formula 9 (D5). Set t = 1 and k = √3/3. The two points have
elementary symmetric functions 1+i and 2i/3. -/
noncomputable section
namespace BBP.Evaluations
open Real BBP.Transform

theorem d5_sum : HasSum (term 2 (531441/4096) 24 coefD5) (π^2) := by
  let k := Real.sqrt 3 / 3
  have hk : 0 ≤ k := by unfold k; positivity
  have hk2 : k^2 = 1/3 := by
    unfold k
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hkt : k*1 < 1 := by nlinarith
  obtain ⟨ha,hb,_⟩ := insidePair hk (by norm_num) hkt
  refine d5_block ?_ ?_ ha hb ?_
  · rw [pt, pt, ← add_div, div_eq_iff (pnz 1)]
    push_cast
    linear_combination -Complex.I_sq
  · have hc : (k:ℂ)^2 = 1/3 := by rw [← Complex.ofReal_pow, hk2]; norm_num
    rw [pt, pt, div_mul_div_comm, div_eq_iff (mul_ne_zero (pnz 1) (pnz 1))]
    push_cast
    linear_combination -hc - (1/3+2/3*Complex.I)*Complex.I_sq
  · have hr : rad k ((1:ℝ):ℂ) = 2/3 := by
      have hq : qpair k 1 = 2/3 := by rw [qpair, hk2]; norm_num
      rw [rad_cast, hq]
      norm_num
    have h := paired k 1 hk (by norm_num) hkt
    rw [hr, Real.arctan_one] at h
    linear_combination 2*h

#print axioms d5_sum
end BBP.Evaluations
end

