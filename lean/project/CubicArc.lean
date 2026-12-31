import CubicProjections

-- Trilog.lean
/-! A change of coordinates for the three-variable dilogarithm relation.
Each logarithm is lifted by comparing products or quotients of two
numbers from the open right half-plane. -/
noncomputable section
namespace BBP.Evaluations.Triple

def U (a : ℂ) := 1/(1-a)
def A (u : ℂ) := (u-1)/u

private theorem rightNe {x : ℂ} (h : 0 < x.re) : x ≠ 0 := by
  intro e
  simp [e] at h

private theorem right {x : ℂ} (h : ‖x‖ < 1) : 0 < (1-x).re := by
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm x).trans_lt h)

theorem A_U {a : ℂ} (ha : ‖a‖ < 1) : A (U a) = a := by
  have hn := rightNe (right ha)
  rw [A,U,div_eq_iff (div_ne_zero one_ne_zero hn)]
  field_simp
  ring

theorem U_re {a : ℂ} (ha : ‖a‖ < 1) : 1/2 < (U a).re := by
  have hn : 0 < Complex.normSq (1-a) := Complex.normSq_pos.mpr (rightNe (right ha))
  have hh : ‖a‖^2 < 1 := by nlinarith [norm_nonneg a]
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  rw [U,Complex.div_re,← add_div,lt_div_iff₀ hn]
  simp only [Complex.normSq_apply, Complex.one_re, Complex.one_im,
    Complex.sub_re, Complex.sub_im]
  nlinarith

theorem tripleSum {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hs : a*b + b*c + c*a - 2*a*b*c = 1) : U a + U b + U c = 2 := by
  have ha' := rightNe (right ha)
  have hb' := rightNe (right hb)
  have hc' := rightNe (right hc)
  have e (x : ℂ) (h : 1-x ≠ 0) : U x * (1-x) = 1 := div_mul_cancel₀ _ h
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha' hb') hc')
  linear_combination (1-b)*(1-c)*e a ha' + (1-a)*(1-c)*e b hb' +
    (1-a)*(1-b)*e c hc' - hs

private theorem inside {u : ℂ} (hu : 1/2 < u.re) : ‖A u‖ < 1 := by
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr (rightNe (by linarith))
  rw [A,norm_div,div_lt_one hp]
  have hs : ‖u-1‖^2 < ‖u‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  nlinarith [norm_nonneg (u-1)]

theorem facts {u : ℂ} (hu : 1/2 < u.re) (hu' : u.re < 1) :
    ‖A u‖ < 1 ∧ A u ≠ 0 ∧ -A u ∈ Complex.slitPlane := by
  have hn : u ≠ 0 := rightNe (by linarith)
  have hn' : u-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,Complex.one_re] at hu'
    exact lt_irrefl _ hu'
  refine ⟨inside hu,div_ne_zero hn' hn,?_⟩
  have hp : 0 < Complex.normSq u := Complex.normSq_pos.mpr hn
  by_cases hi : u.im = 0
  · left
    rw [Complex.neg_re, A, Complex.div_re, ← add_div, neg_pos, Complex.sub_re,
      Complex.one_re, hi, mul_zero, add_zero]
    exact div_neg_of_neg_of_pos (by nlinarith) hp
  · right
    rw [Complex.neg_im,A,Complex.div_im,← sub_div,Complex.sub_re,Complex.sub_im,
      Complex.one_im,Complex.one_re]
    apply neg_ne_zero.mpr
    apply div_ne_zero _ hp.ne'
    convert hi using 1
    ring

theorem twoLogs {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x*y) = Complex.log x + Complex.log y ∧
    Complex.log (x/y) = Complex.log x - Complex.log y := by
  obtain ⟨ax,bx⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  obtain ⟨ay,by'⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  constructor
  · have h : Complex.exp (Complex.log x + Complex.log y) = x*y := by
      rw [Complex.exp_add, Complex.exp_log (rightNe hx), Complex.exp_log (rightNe hy)]
    rw [← h]
    apply Complex.log_exp <;> rw [Complex.add_im, Complex.log_im, Complex.log_im] <;> linarith
  · have h : Complex.exp (Complex.log x - Complex.log y) = x/y := by
      rw [Complex.exp_sub, Complex.exp_log (rightNe hx), Complex.exp_log (rightNe hy)]
    rw [← h]
    apply Complex.log_exp <;> rw [Complex.sub_im, Complex.log_im, Complex.log_im] <;> linarith

theorem logs {u v w : ℂ} (hu : 1/2 < u.re) (hv : 1/2 < v.re) (hw : 1/2 < w.re)
    (hs : u+v+w=2) :
    Complex.log (1-A u*A v) = Complex.log (1-A u) + Complex.log (1-A v) +
      Complex.log (-A w) - Complex.log (1-A w) := by
  have hu₀ : u ≠ 0 := rightNe (by linarith)
  have hv₀ : v ≠ 0 := rightNe (by linarith)
  have hw₀ : w ≠ 0 := rightNe (by linarith)
  have hr : 0 < (1-w).re := by
    have e := congrArg Complex.re hs
    norm_num at e
    rw [Complex.sub_re,Complex.one_re]
    linarith
  have hp : 0 < (1-A u*A v).re := by
    apply right
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (inside hu).le) (inside hv)
  have h1 : (1-A u*A v)/(1-w) = (1-A u)*(1-A v) := by
    rw [div_eq_iff (rightNe hr)]
    unfold A
    field_simp
    linear_combination hs
  have h2 : (1-w)*(1-A w) = -A w := by
    unfold A
    field_simp
    ring
  have h := (twoLogs hp hr).2
  rw [h1,(twoLogs (right (inside hu)) (right (inside hv))).1] at h
  rw [← h2,(twoLogs hr (right (inside hw))).1]
  linear_combination -h

#print axioms tripleSum
#print axioms logs
#print axioms facts
end BBP.Evaluations.Triple
end

-- ArcGeom.lean
/-! Geometry of the two arcs on the circle of radius 2^(-1/3). -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

def A9 (x : ℂ) := (1+I)/(2*x)
def B9 (x : ℂ) := (1-I)/(2*x)
def D9a (x : ℂ) := -1/(2*x*(1+x))
def E9a (x : ℂ) := -x^2/(1+x)^2

def d9a (x : ℂ) := -x^2/(1+x)
def h9a (x : ℂ) := x/(1+x)^2

end BBP.Evaluations.Nine
end

-- ArcBounds.lean
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

def OnArc (x : ℂ) : Prop := ‖x‖^3 = 1/2 ∧ -(‖x‖/2) ≤ x.re

theorem onArc {q t : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2)
    (ht : |t| ≤ 2*Real.pi/3) : OnArc ((q:ℂ)*exp ((t:ℂ)*I)) := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (show 2*Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) ht
  have c : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  rw [c, Real.cos_abs] at hc
  unfold OnArc
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos hq, hq3, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re]
  simp only [mul_I_re,mul_I_im,ofReal_im,ofReal_re,neg_zero,Real.exp_zero,one_mul]
  exact ⟨trivial, by nlinarith⟩

set_option maxHeartbeats 1600000 in
theorem arcInside {x : ℂ} (h : OnArc x) :
    x ∈ slitPlane ∧ ‖x‖ < 1 ∧ 0 < (x/(1+x)).re ∧
    ‖A9 x‖ < 1 ∧ ‖B9 x‖ < 1 ∧ ‖D9a x‖ < 1 ∧ ‖E9a x‖ < 1 ∧
    ‖d9a x‖ < 1 ∧ ‖h9a x‖ < 1 := by
  obtain ⟨hn,hr⟩ := h
  have hl : 3/4 < ‖x‖ := by
    by_contra! g
    have := pow_le_pow_left₀ (norm_nonneg _) g 3
    linarith
  have hu : ‖x‖ < 1 := by
    by_contra! g
    linarith [one_le_pow₀ g (n:=3)]
  have hp : 0 < ‖x‖ := by linarith
  have hy : ‖1+x‖^2 = 1+2*x.re+‖x‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,add_re,add_im,one_re,one_im]
    ring
  have hz : ‖x‖ < ‖1+x‖^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)]
  have hz' : ‖x‖ < ‖1+x‖ := by nlinarith [norm_nonneg (1+x)]
  have hpos : 0 < ‖1+x‖ := hp.trans hz'
  have ht : 0 < (x/(1+x)).re := by
    rw [div_re, ← add_div]
    apply div_pos _ (normSq_pos.mpr (norm_pos_iff.mp hpos))
    have hq : 1/2 < ‖x‖^2 := by nlinarith
    have hq2 := hq
    rw [Complex.sq_norm,normSq_apply] at hq
    rw [add_re,add_im,one_re,one_im]
    nlinarith
  have hs : x ∈ slitPlane := by
    by_cases hi : x.im = 0
    · left
      have e : ‖x‖^2 = x.re*x.re := by rw [Complex.sq_norm,normSq_apply,hi]; ring
      by_contra! g
      nlinarith [mul_nonneg (show 0 ≤ x.re+‖x‖/2 by linarith)
        (show 0 ≤ ‖x‖/2-x.re by linarith)]
    · exact Or.inr hi
  have aux (z : ℂ) (he : ‖z‖^2=2) : ‖z/(2*x)‖ < 1 := by
    rw [norm_div, norm_mul,show ‖(2:ℂ)‖=2 by norm_num,div_lt_one (by positivity)]
    nlinarith [norm_nonneg z]
  refine ⟨hs,hu,ht,aux _ (by rw [Complex.sq_norm,normSq_apply];norm_num),
    aux _ (by rw [Complex.sq_norm,normSq_apply];norm_num),?_,?_,?_,?_⟩
  · rw [D9a,norm_div,norm_neg,norm_one,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,
      div_lt_one (by positivity)]
    nlinarith
  · rw [E9a,norm_div,norm_neg,norm_pow,norm_pow,div_lt_one (by positivity)]
    nlinarith
  · rw [d9a,norm_div,norm_neg,norm_pow,div_lt_one hpos]
    nlinarith
  · rw [h9a,norm_div,norm_pow,div_lt_one (by positivity)]
    exact hz

#print axioms onArc
#print axioms arcInside
end BBP.Evaluations.Nine
end

-- ArcRLog.lean
/-! The auxiliary coordinate x/(1+x) keeps each two-factor
logarithmic lift strictly within the principal strip. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

set_option maxHeartbeats 1800000 in
theorem arcRLogs {x : ℂ} (hx : ‖x‖ < 1) (ht : 0 < (x/(1+x)).re)
    (ha : ‖A9 x‖ < 1) (hb : ‖B9 x‖ < 1) (hd : ‖D9a x‖ < 1) (he : ‖E9a x‖ < 1) :
    log (1-D9a x) = log (1+A9 x) + log (1+B9 x) + log x - log (1+x) ∧
    log (1-E9a x) = log (1+A9 x) + log (1+B9 x) + log 2 + 2*(log x-log (1+x)) := by
  let t := x/(1+x)
  let M := (1+A9 x)*(1+B9 x)
  have pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (1-z).re := by
    rw [sub_re,one_re]
    exact sub_pos.mpr ((re_le_norm z).trans_lt h)
  have plus {z : ℂ} (h : ‖z‖ < 1) : 0 < (1+z).re := by
    simpa using pos (z := -z) (by simpa using h)
  have ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
    intro e
    simp [e] at h
  have nx : x ≠ 0 := by
    intro e
    simp [e] at ht
  have ny := ne (plus hx)
  have n₂ : (2:ℂ)*x ≠ 0 := mul_ne_zero (by norm_num) nx
  have t₀ : t ≠ 0 := ne ht
  have tx : t*(1+x) = x := div_mul_cancel₀ _ ny
  have da : D9a x * (2*x*(1+x)) = -1 := div_mul_cancel₀ _ (mul_ne_zero n₂ ny)
  have ea : E9a x * (1+x)^2 = -x^2 := div_mul_cancel₀ _ (pow_ne_zero _ ny)
  have ab : M*(2*x)^2 = 4*x^2 + 4*x + 2 := by
    have e₁ : (1+A9 x)*(2*x) = 2*x+(1+I) := by
      rw [add_mul,one_mul,A9,div_mul_cancel₀ _ n₂]
    have e₂ : (1+B9 x)*(2*x) = 2*x+(1-I) := by
      rw [add_mul,one_mul,B9,div_mul_cancel₀ _ n₂]
    rw [show M*(2*x)^2 = ((1+A9 x)*(2*x))*((1+B9 x)*(2*x)) by unfold M; ring,e₁,e₂]
    linear_combination -I_sq
  have q₁ : (1-D9a x)/t = M := by
    rw [div_eq_iff t₀]
    apply mul_right_cancel₀ (show (4:ℂ)*x*(1+x) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) nx) ny)
    linear_combination -2*da - 4*x*M*tx - ab
  have q₂ : (1-E9a x)/t = 2*(1-D9a x) := by
    rw [div_eq_iff t₀]
    apply mul_right_cancel₀ (pow_ne_zero 2 ny)
    linear_combination -ea + da - 2*(1-D9a x)*(1+x)*tx
  have htx : log x = log t + log (1+x) := by
    have e := (Triple.twoLogs (x := t) ht (plus hx)).1
    rwa [tx] at e
  have e₁ := (Triple.twoLogs (y := t) (pos hd) ht).2
  have e₂ := (Triple.twoLogs (y := t) (pos he) ht).2
  rw [q₁,show M = (1+A9 x)*(1+B9 x) from rfl,
    (Triple.twoLogs (plus ha) (plus hb)).1] at e₁
  rw [q₂,(Triple.twoLogs (x := 2) (by norm_num) (pos hd)).1] at e₂
  constructor
  · linear_combination -e₁ - htx
  · linear_combination -e₁ - e₂ - 2*htx

#print axioms arcRLogs
end BBP.Evaluations.Nine
end

-- ArcSLog.lean
/-! Branch control for the second curve.  Each product or quotient
below uses only factors in the open right half-plane. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

theorem arcSLogs {x : ℂ} (hx : ‖x‖ < 1) (hd : ‖d9a x‖ < 1) (_hh : ‖h9a x‖ < 1) :
    log (1-x^2) = log (1-x) + log (1+x) ∧
    log (1-x^3) = log (1-x) + log (1-d9a x) + log (1+x) ∧
    log (1-h9a x) = log (1-d9a x) - log (1+x) := by
  have pos {t : ℂ} (ht : ‖t‖ < 1) : 0 < (1-t).re := by
    rw [sub_re,one_re]
    exact sub_pos.mpr ((re_le_norm t).trans_lt ht)
  have h₁ := pos hx
  have h₂ : 0 < (1+x).re := by simpa using pos (t := -x) (by simpa using hx)
  have h₃ := pos (t := x^3) (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide))
  have ne {t : ℂ} (h : 0 < t.re) : t ≠ 0 := by
    intro e
    simp [e] at h
  have dp : d9a x * (1+x) = -x^2 := div_mul_cancel₀ _ (ne h₂)
  have hp : h9a x * (1+x)^2 = x := div_mul_cancel₀ _ (pow_ne_zero _ (ne h₂))
  refine ⟨?_,?_,?_⟩
  · rw [show 1-x^2 = (1-x)*(1+x) by ring, (Triple.twoLogs h₁ h₂).1]
  · have e : (1-x^3)/(1-x) = (1-d9a x)*(1+x) := by
      rw [div_eq_iff (ne h₁)]
      linear_combination (1-x) * dp
    have h := (Triple.twoLogs h₃ h₁).2
    rw [e,(Triple.twoLogs (pos hd) h₂).1] at h
    linear_combination -h
  · have e : 1-h9a x = (1-d9a x)/(1+x) := by
      rw [eq_div_iff (ne h₂)]
      apply mul_right_cancel₀ (ne h₂)
      linear_combination dp - hp
    rw [e, (Triple.twoLogs (pos hd) h₂).2]

#print axioms arcSLogs
end BBP.Evaluations.Nine
end

-- D9Logs.lean
/-! Principal logarithms for the last Abel relation. The factors
x/(1+x), 1+x, and 2(1+x) are all in the open right half-plane. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

private theorem posComplement {z : ℂ} (h : ‖z‖ < 1) : 0 < (1-z).re := by
  rw [sub_re, one_re]
  exact sub_pos.mpr ((re_le_norm z).trans_lt h)

theorem lastLogs (x : ℂ) (h3 : x^3 = 1/2) (hx : ‖x‖ < 1)
    (ht : 0 < (x/(1+x)).re) (hh : ‖h9a x‖ < 1) (he : ‖E9a x‖ < 1) :
    log (h9a x) = log x - 2*log (1+x) ∧
    log (1-E9a x) - log (1-h9a x) = log x + log 2 := by
  have hb : 0 < (1+x).re := by
    simpa only [sub_neg_eq_add] using posComplement (by simpa using hx : ‖-x‖ < 1)
  have hn : 1+x ≠ 0 := by intro e; simp [e] at hb
  have hxlog := (Triple.twoLogs ht hb).1
  rw [div_mul_cancel₀ _ hn] at hxlog
  constructor
  · have eqh : h9a x = x/(1+x)/(1+x) := by unfold h9a; field_simp
    rw [eqh, (Triple.twoLogs ht hb).2, hxlog]
    ring
  · have hp := posComplement hh
    have hn' : 1-h9a x ≠ 0 := by intro e; simp [e] at hp
    have hfactor : (1-E9a x)/(1-h9a x) = 2*x := by
      rw [div_eq_iff hn']
      unfold E9a h9a
      field_simp
      linear_combination -2*h3
    have h2 : 0 < (2:ℂ).re := by norm_num
    have h2b : 0 < (2*(1+x)).re := by rw [two_mul,add_re]; exact add_pos hb hb
    have e : 2*x = x/(1+x)*(2*(1+x)) := by field_simp
    rw [← (Triple.twoLogs (posComplement he) hp).2, hfactor, e,
        (Triple.twoLogs ht h2b).1, (Triple.twoLogs h2 hb).1, hxlog]
    ring

#print axioms lastLogs
end BBP.Evaluations.Nine
end

-- ArcW.lean
/-! The two nonreal cube roots on the selected arcs. -/
noncomputable section
namespace BBP.Evaluations.Nine
open BBP.Evaluations.Cube Real

theorem w_exp : w = Complex.exp (((2*π/3:ℝ):ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [w, Complex.mul_re, Complex.mul_im]

theorem w2_exp : w^2 = Complex.exp (((-(2*π/3):ℝ):ℂ)*Complex.I) := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← w_exp,
    Complex.inv_eq_conj wnorm, w2]

theorem log_arcX (q t : ℝ) (hq : 0 < q) (ht : |t| ≤ 2*π/3) :
    Complex.log ((q:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) =
      (Real.log q:ℂ) + (t:ℂ)*Complex.I := by
  have he : Complex.exp ((Real.log q:ℂ) + (t:ℂ)*Complex.I) =
      (q:ℂ)*Complex.exp ((t:ℂ)*Complex.I) := by
    rw [Complex.exp_add,Complex.ofReal_log hq.le,Complex.exp_log (by exact_mod_cast hq.ne')]
  rw [← he]
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  apply Complex.log_exp <;> simp [Complex.mul_im] <;> linarith [Real.pi_pos]

#print axioms w_exp
#print axioms w2_exp
#print axioms log_arcX
end BBP.Evaluations.Nine
end

-- ArcLogs.lean


-- Triple.lean
/-! A three-variable dilogarithm identity. The reciprocal complements move
along segments from the common value 2/3. Their sum remains 2, which makes
the logarithmic coefficients of all three derivatives vanish. -/
noncomputable section
namespace BBP.Evaluations
namespace Triple

private def G (a b c : ℂ) :=
  2*(li2 a + li2 b + li2 c) - (li2 (a*b) + li2 (b*c) + li2 (c*a)) -
    (Complex.log (-a)*Complex.log (-b) + Complex.log (-b)*Complex.log (-c) +
      Complex.log (-c)*Complex.log (-a))

private def Regular (a : ℂ) : Prop := ‖a‖ < 1 ∧ a ≠ 0 ∧ -a ∈ Complex.slitPlane

private lemma liD {f : ℂ → ℂ} {x p : ℂ} (hf : HasDerivAt f (f x * p) x)
    (h : ‖f x‖ < 1) (hn : f x ≠ 0) :
    HasDerivAt (fun t => li2 (f t)) (-Complex.log (1-f x)*p) x := by
  have hr := (li2_deriv h hn).comp x hf
  rw [← mul_assoc, div_mul_cancel₀ _ hn] at hr
  exact hr

private lemma logD {f : ℂ → ℂ} {x p : ℂ} (hf : HasDerivAt f (f x * p) x)
    (h : Regular (f x)) : HasDerivAt (fun t => Complex.log (-f t)) p x := by
  have hl := hf.neg.clog h.2.2
  simp only [Pi.neg_apply] at hl
  rw [neg_div_neg_eq, mul_div_cancel_left₀ _ h.2.1] at hl
  exact hl

private lemma pairD {f g : ℂ → ℂ} {x p q : ℂ}
    (hf : HasDerivAt f (f x * p) x) (hg : HasDerivAt g (g x * q) x)
    (a : Regular (f x)) (b : Regular (g x)) :
    HasDerivAt (fun t => li2 (f t*g t)) (-Complex.log (1-f x*g x)*(p+q)) x := by
  have hp : HasDerivAt (fun t => f t*g t) (f x*g x*(p+q)) x := by
    have he := hf.mul hg
    rw [show f x*p*g x + f x*(g x*q) = f x*g x*(p+q) by ring] at he
    exact he
  have h : ‖f x*g x‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) a.1.le) b.1
  exact liD (f := fun t => f t*g t) hp h (mul_ne_zero a.2.1 b.2.1)

private def Rel (a b c : ℂ) : Prop :=
  Complex.log (1-a*b) =
    Complex.log (1-a) + Complex.log (1-b) + Complex.log (-c) - Complex.log (1-c)

set_option maxHeartbeats 1200000 in
private lemma stationary {f g h : ℂ → ℂ} {x p q r : ℂ}
    (hf : HasDerivAt f (f x*p) x) (hg : HasDerivAt g (g x*q) x)
    (hh : HasDerivAt h (h x*r) x)
    (a : Regular (f x)) (b : Regular (g x)) (c : Regular (h x))
    (ab : Rel (f x) (g x) (h x)) (bc : Rel (g x) (h x) (f x))
    (ca : Rel (h x) (f x) (g x)) :
    HasDerivAt (fun t => G (f t) (g t) (h t)) 0 x := by
  have d₁ := (((liD hf a.1 a.2.1).add (liD hg b.1 b.2.1)).add
    (liD hh c.1 c.2.1)).const_mul 2
  have d₂ := ((pairD hf hg a b).add (pairD hg hh b c)).add (pairD hh hf c a)
  have u := logD hf a
  have v := logD hg b
  have w := logD hh c
  have d₃ := ((u.mul v).add (v.mul w)).add (w.mul u)
  have D := (d₁.sub d₂).sub d₃
  unfold Rel at ab bc ca
  rw [ab,bc,ca] at D
  convert D using 1
  · rfl
  ring

private def V (u t : ℂ) : ℂ := 2/3 + t*(u-2/3)
private def X (u t : ℂ) : ℂ := A (V u t)

private lemma half {u : ℂ} (hu : 1/2 < u.re) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1/2 < (V u t).re := by
  have he : (V u t).re = 2/3 + t*(u.re-2/3) := by
    norm_num [V, Complex.div_re, Complex.div_im, Complex.mul_re]
  rw [he]
  rcases eq_or_lt_of_le ht.1 with e|e
  · rw [← e]
    norm_num
  nlinarith [ht.2,mul_pos e (sub_pos.mpr hu)]

private lemma alongD {u t : ℂ} (hu : 1/2 < (V u t).re) (hu' : (V u t).re < 1) :
    Regular (X u t) ∧ ∃ p, HasDerivAt (X u) (X u t*p) t := by
  have h : Regular (X u t) := facts hu hu'
  have hn : V u t ≠ 0 := by
    intro e
    rw [e,Complex.zero_re] at hu
    norm_num at hu
  have hd : HasDerivAt (V u) (u-2/3) t := by
    unfold V
    simpa using (((hasDerivAt_id' t).mul_const (u-2/3)).const_add (2/3))
  have hd' := ((hd.sub_const 1).div hd hn)
  have hdv : DifferentiableAt ℂ (X u) t := hd'.differentiableAt
  refine ⟨h, deriv (X u) t / X u t, ?_⟩
  rw [mul_div_cancel₀ _ h.2.1]
  exact hdv.hasDerivAt

set_option maxHeartbeats 1000000 in
private lemma along {u v w : ℂ} (hu : 1/2 < u.re) (hv : 1/2 < v.re)
    (hw : 1/2 < w.re) (hs : u+v+w=2) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s : ℂ => G (X u s) (X v s) (X w s)) 0 (t:ℂ) := by
  have ha := half hu ht
  have hb := half hv ht
  have hc := half hw ht
  have he : V u t + V v t + V w t = 2 := by
    unfold V
    linear_combination (t:ℂ)*hs
  have hr := congrArg Complex.re he
  norm_num [Complex.add_re] at hr
  obtain ⟨a,p,hp⟩ := alongD ha (by linarith)
  obtain ⟨b,q,hq⟩ := alongD hb (by linarith)
  obtain ⟨c,r,hr'⟩ := alongD hc (by linarith)
  exact stationary hp hq hr' a b c (logs ha hb hc he)
    (logs hb hc ha (by rw [← he]; ring)) (logs hc ha hb (by rw [← he]; ring))

theorem constant {f : ℂ → ℂ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f 0 (t:ℂ)) : f 1 = f 0 := by
  have he (z : ℂ) : (z*f 1).re = (z*f 0).re := by
    have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ => (z*f (s:ℂ)).re) 0 t := by
      have hv := ((h t ht).const_mul z).real_of_complex
      rw [mul_zero,Complex.zero_re] at hv
      exact hv
    have hc : ContinuousOn (fun s : ℝ => (z*f (s:ℂ)).re) (Set.Icc 0 1) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    simpa using endpoint (show (0:ℝ) < 1 by norm_num) hc
      (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  apply Complex.ext
  · simpa using he 1
  · simpa [Complex.mul_re] using he (-Complex.I)

end Triple

open Triple

theorem tripleDisc (a b c : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hs : 1/(1-a)+1/(1-b)+1/(1-c)=2) :
    2*(li2 a + li2 b + li2 c) - (li2 (a*b) + li2 (b*c) + li2 (c*a)) -
      (Complex.log (-a)*Complex.log (-b) + Complex.log (-b)*Complex.log (-c) +
        Complex.log (-c)*Complex.log (-a)) =
      6*li2 (-1/2) - 3*li2 (1/4) - 3*Complex.log (1/2)^2 := by
  have h := Triple.constant (Triple.along (U_re ha) (U_re hb) (U_re hc) hs)
  have h₀ (u : ℂ) : X u 0 = -1/2 := by norm_num [X,V,A]
  have h₁ (u : ℂ) : X u 1 = A u := by
    unfold X V
    congr 1
    ring
  simp only [h₁,A_U ha,A_U hb,A_U hc,h₀] at h
  change G a b c = _
  rw [h,G,show (-1/2:ℂ)*(-1/2)=1/4 by norm_num,show -(-1/2:ℂ)=1/2 by norm_num]
  ring

#print axioms tripleDisc
end BBP.Evaluations
end

-- ArcPath.lean
/-! Restrict a holomorphic function to the relevant circular arc.
Only a zero derivative on that arc is required. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

theorem arcPath {q t : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2)
    (ht : |t| ≤ 2*Real.pi/3) {f : ℂ → ℂ}
    (hf : ∀ x : ℂ, OnArc x → HasDerivAt f 0 x) :
    f ((q:ℂ)*exp ((t:ℂ)*I)) = f q := by
  let g (z : ℂ) := (q:ℂ)*exp (z*((t:ℂ)*I))
  have h (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun z : ℂ => f (g z)) 0 (s:ℂ) := by
    have hb : |s*t| ≤ 2*Real.pi/3 := by
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ht
    have hx : OnArc (g s) := by
      have h := onArc hq hq3 hb
      rw [ofReal_mul,mul_assoc] at h
      exact h
    have d := ((hasDerivAt_id' (s:ℂ)).mul_const ((t:ℂ)*I)).cexp.const_mul (q:ℂ)
    have dh := (hf _ hx).comp (s:ℂ) d
    rw [zero_mul] at dh
    exact dh
  simpa [g] using Triple.constant h

#print axioms arcPath
end BBP.Evaluations.Nine
end

-- ArcDer.lean
/-! Two stationary combinations on the cubic arcs. Logarithmic derivatives
keep the cancellation local to each argument. The first combination accounts
for the Gaussian pair. In the second, the common pentagon argument is
eliminated before differentiation, so no dilogarithm outside the disc occurs. -/

noncomputable section
namespace BBP.Evaluations.Nine
open Complex

def R9 (x : ℂ) : ℂ :=
  -2*(li2 (-A9 x) + li2 (-B9 x)) - 2*li2 (-x) + li2 (D9a x) - li2 (E9a x)/2 -
    log 2 * (log x - log (1+x)) - log x ^ 2 - (log x - log (1+x)) ^ 2/2

def S9 (x : ℂ) : ℂ :=
  li2 x + li2 (x^2) + 2*li2 (d9a x) - li2 (h9a x) - li2 (x^3) - log (1+x)^2

private lemma arcLi {f : ℂ → ℂ} {x u : ℂ} (hf : HasDerivAt f (f x * u) x)
    (h : ‖f x‖ < 1) (hn : f x ≠ 0) :
    HasDerivAt (fun t => li2 (f t)) (-log (1-f x)*u) x := by
  have hl := (li2_deriv h hn).comp x hf
  rw [← mul_assoc, div_mul_cancel₀ _ hn] at hl
  exact hl

private lemma arcDiv {f g : ℂ → ℂ} {x u v : ℂ}
    (hf : HasDerivAt f (f x * u) x) (hg : HasDerivAt g (g x * v) x)
    (hn : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) (f x / g x * (u-v)) x := by
  apply HasDerivAt.congr_deriv (hf.div hg hn)
  field_simp

private lemma arcMul {f g : ℂ → ℂ} {x u v : ℂ}
    (hf : HasDerivAt f (f x * u) x) (hg : HasDerivAt g (g x * v) x) :
    HasDerivAt (fun t => f t * g t) (f x * g x * (u+v)) x := by
  apply HasDerivAt.congr_deriv (hf.mul hg)
  ring

private lemma arcNeg {f : ℂ → ℂ} {x u : ℂ} (hf : HasDerivAt f (f x * u) x) :
    HasDerivAt (fun t => -f t) (-f x * u) x := by
  rw [neg_mul]
  exact hf.neg

private lemma arcConst (x c : ℂ) : HasDerivAt (fun _ => c) (c*0) x := by
  rw [mul_zero]
  exact hasDerivAt_const x c

private lemma arcFacts {x : ℂ} (hx : x ∈ slitPlane) (hn : ‖x‖ < 1) :
    x ≠ 0 ∧ 1+x ≠ 0 ∧ 1+x ∈ slitPlane ∧
    HasDerivAt (fun t => t) (x*(1/x)) x ∧
    HasDerivAt (fun t => 1+t) ((1+x)*(1/(1+x))) x := by
  have nx : x ≠ 0 := by
    intro e
    simp [e,slitPlane] at hx
  have h : 0 < (1+x).re := by
    have hr := re_le_norm (-x)
    rw [neg_re,norm_neg] at hr
    rw [add_re,one_re]
    linarith
  have ny : 1+x ≠ 0 := by
    intro e
    simp [e] at h
  refine ⟨nx,ny,Or.inl h,?_,?_⟩
  · rw [mul_div_cancel₀ _ nx]
    exact hasDerivAt_id' x
  · rw [mul_div_cancel₀ _ ny]
    exact (hasDerivAt_id' x).const_add 1

set_option maxHeartbeats 500000 in
theorem R9_der {x : ℂ} (hx : x ∈ slitPlane) (hn : ‖x‖ < 1)
    (ha : ‖A9 x‖ < 1) (hb : ‖B9 x‖ < 1)
    (hd : ‖D9a x‖ < 1) (he : ‖E9a x‖ < 1)
    (hld : log (1-D9a x) = log (1+A9 x) + log (1+B9 x) + log x - log (1+x))
    (hle : log (1-E9a x) = log (1+A9 x) + log (1+B9 x) + log 2 + 2*(log x-log (1+x))) :
    HasDerivAt R9 0 x := by
  obtain ⟨nx,ny,hy,dx,dy⟩ := arcFacts hx hn
  have n2 : (2:ℂ)*x ≠ 0 := mul_ne_zero (by norm_num) nx
  have nplus : (1:ℂ)+I ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    norm_num at h
  have nminus : (1:ℂ)-I ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    norm_num at h
  have d2 := arcMul (arcConst x 2) dx
  have da : HasDerivAt A9 (A9 x * (0-(0+1/x))) x :=
    arcDiv (arcConst x (1+I)) d2 n2
  have db : HasDerivAt B9 (B9 x * (0-(0+1/x))) x :=
    arcDiv (arcConst x (1-I)) d2 n2
  have dd : HasDerivAt D9a (D9a x * (0-(0+1/x+1/(1+x)))) x :=
    arcDiv (arcConst x (-1)) (arcMul d2 dy) (mul_ne_zero n2 ny)
  have de : HasDerivAt E9a (E9a x * (1/x+1/x-(1/(1+x)+1/(1+x)))) x := by
    have e0 := arcDiv (arcNeg (arcMul dx dx)) (arcMul dy dy) (mul_ne_zero ny ny)
    unfold E9a
    simp only [pow_two]
    exact e0
  have la := arcLi (f := fun t => -A9 t) (arcNeg da) (by simpa using ha)
    (neg_ne_zero.mpr (div_ne_zero nplus n2))
  have lb := arcLi (f := fun t => -B9 t) (arcNeg db) (by simpa using hb)
    (neg_ne_zero.mpr (div_ne_zero nminus n2))
  have ld := arcLi dd hd (div_ne_zero (by norm_num) (mul_ne_zero n2 ny))
  have le := arcLi de he (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 nx)) (pow_ne_zero 2 ny))
  have lm := arcLi (f := fun t => -t) (arcNeg dx) (by simpa using hn) (neg_ne_zero.mpr nx)
  have du := (hasDerivAt_id' x).clog hx
  have dv := ((hasDerivAt_id' x).const_add 1).clog hy
  have d := (du.sub dv)
  have t := ((((la.add lb).const_mul (-2)).sub (lm.const_mul 2)).add ld).sub (le.div_const 2)
  have r := ((t.sub (d.const_mul (log 2))).sub (du.pow 2)).sub ((d.pow 2).div_const 2)
  convert r using 1
  · rfl
  simp only [sub_neg_eq_add,hld,hle,Pi.sub_apply]
  ring

set_option maxHeartbeats 500000 in
theorem S9_der {x : ℂ} (hx : x ∈ slitPlane) (hn : ‖x‖ < 1)
    (hd : ‖d9a x‖ < 1) (hh : ‖h9a x‖ < 1)
    (hl2 : log (1-x^2) = log (1-x) + log (1+x))
    (hl3 : log (1-x^3) = log (1-x) + log (1-d9a x) + log (1+x))
    (hlh : log (1-h9a x) = log (1-d9a x) - log (1+x)) :
    HasDerivAt S9 0 x := by
  obtain ⟨nx,ny,hy,dx,dy⟩ := arcFacts hx hn
  have d2 : HasDerivAt (fun t => t^2) (x^2 * (1/x+1/x)) x := by
    simp only [sq]
    exact arcMul dx dx
  have d3 : HasDerivAt (fun t => t^3) (x^3 * (1/x+1/x+1/x)) x := by
    simp only [show ∀ t : ℂ, t^3 = t^2*t from fun t => pow_succ t 2]
    exact arcMul d2 dx
  have dd : HasDerivAt d9a (d9a x * (1/x+1/x-1/(1+x))) x :=
    arcDiv (arcNeg d2) dy ny
  have dh : HasDerivAt h9a (h9a x * (1/x-(1/(1+x)+1/(1+x)))) x := by
    have e0 := arcDiv dx (arcMul dy dy) (mul_ne_zero ny ny)
    unfold h9a
    simp only [pow_two]
    exact e0
  have lx := arcLi (f := fun t => t) dx hn nx
  have l2 := arcLi (f := fun t => t^2) d2 (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)) (pow_ne_zero 2 nx)
  have l3 := arcLi (f := fun t => t^3) d3 (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)) (pow_ne_zero 3 nx)
  have ld := arcLi dd hd (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 nx)) ny)
  have lh := arcLi dh hh (div_ne_zero nx (pow_ne_zero 2 ny))
  have dv := ((hasDerivAt_id' x).const_add 1).clog hy
  have r := (((((lx.add l2).add (ld.const_mul 2)).sub lh).sub l3).sub (dv.pow 2))
  convert r using 1
  · rfl
  rw [hl2,hl3,hlh]
  ring

#print axioms R9_der
#print axioms S9_der
end BBP.Evaluations.Nine
end

-- ArcEval.lean
/-! The two constants on the entire closed arc. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

theorem arcRS {q t : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) (ht : |t| ≤ 2*Real.pi/3) :
    R9 ((q:ℂ)*exp ((t:ℂ)*I)) = R9 q ∧ S9 ((q:ℂ)*exp ((t:ℂ)*I)) = S9 q := by
  constructor
  · apply arcPath hq hq3 ht
    intro x hx
    obtain ⟨hs,hn,hu,ha,hb,hd,he,_,_⟩ := arcInside hx
    obtain ⟨hl,hm⟩ := arcRLogs hn hu ha hb hd he
    exact R9_der hs hn ha hb hd he hl hm
  · apply arcPath hq hq3 ht
    intro x hx
    obtain ⟨hs,hn,_,_,_,_,_,hd,hh⟩ := arcInside hx
    obtain ⟨hl,hm,hp⟩ := arcSLogs hn hd hh
    exact S9_der hs hn hd hh hl hm hp

#print axioms arcRS
end BBP.Evaluations.Nine
end

