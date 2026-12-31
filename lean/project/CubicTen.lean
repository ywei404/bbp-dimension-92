import CubicArc
import CubicSeven

-- Li2Dup.lean
/-! The duplication law in the open unit disc, obtained by summing
the even terms and cancelling all odd terms. -/
noncomputable section
namespace BBP.Evaluations

theorem li2_dup {z : ℂ} (hz : ‖z‖ < 1) :
    li2 z + li2 (-z) = li2 (z^2) / 2 := by
  let f : ℕ → ℂ := fun n => z^n/(n:ℂ)^2 + (-z)^n/(n:ℂ)^2
  let g : ℕ → ℕ := fun n => 2*n
  have hg : Function.Injective g := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have hf : ∀ n ∉ Set.range g, f n = 0 := by
    intro n hn
    have ho : ¬ 2 ∣ n := by
      rintro ⟨m,rfl⟩
      exact hn ⟨m,rfl⟩
    have he : (-z)^n = -z^n := by
      have hm : n = 2*(n/2)+1 := by omega
      rw [hm, pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ z]
      ring
    rw [show f n = z^n/(n:ℂ)^2 + (-z)^n/(n:ℂ)^2 by rfl, he, neg_div, add_neg_cancel]
  have hs : HasSum f (li2 z + li2 (-z)) :=
    (li2_sum hz).add (li2_sum (by simpa using hz : ‖-z‖ < 1))
  have h₂ : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  refine hs.unique ((hg.hasSum_iff hf).mp ?_)
  refine ((li2_sum h₂).div_const (2:ℂ)).congr_fun ?_
  intro n
  simp only [Function.comp_apply, f, g, pow_mul, neg_sq, Nat.cast_mul, Nat.cast_ofNat,
    mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms li2_dup
end BBP.Evaluations
end

-- D9Dup.lean
/-! Duplication at the three cubic arguments.
Squaring (1 ± i)x² gives ±ix, so two applications of duplication
replace the four terms in J(x²) + J(−x²) by a single dilogarithm. -/
noncomputable section
namespace BBP.Evaluations.Nine

def J9 (z : ℂ) : ℂ := li2 ((1+Complex.I)*z) + li2 ((1-Complex.I)*z)

theorem insideX (x : ℂ) (h3 : x^3 = 1/2) : ‖x‖ < 1 := by
  have he : ‖x‖^3 = 1/2 := by
    rw [← norm_pow,h3,norm_div,norm_one,
      show (2:ℂ) = ((2:ℕ):ℂ) by norm_num,Complex.norm_natCast]
    norm_num
  by_contra! hn
  have h : 1 ≤ ‖x‖^3 := one_le_pow₀ hn
  linarith

theorem dupX (x : ℂ) (h3 : x^3 = 1/2) :
    li2 x + li2 (-x) = li2 (x^2)/2 :=
  li2_dup (insideX x h3)

theorem dupJ (x : ℂ) (h3 : x^3 = 1/2) :
    J9 (x^2) + J9 (-(x^2)) = li2 (-(x^2))/4 := by
  have h₁ : ((1+Complex.I)*x^2)^2 = Complex.I*x := by
    linear_combination x^4*Complex.I_sq + 2*Complex.I*x*h3
  have h₂ : ((1-Complex.I)*x^2)^2 = -(Complex.I*x) := by
    linear_combination x^4*Complex.I_sq - 2*Complex.I*x*h3
  have hi : ‖Complex.I*x‖ < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact insideX x h3
  have small (z : ℂ) (hz : ‖z^2‖ < 1) : ‖z‖ < 1 := by
    rw [norm_pow] at hz
    by_contra! hn
    exact (not_lt_of_ge (one_le_pow₀ hn)) hz
  have d₁ := li2_dup (small ((1+Complex.I)*x^2) (by rw [h₁]; exact hi))
  have d₂ := li2_dup (small ((1-Complex.I)*x^2) (by rw [h₂,norm_neg]; exact hi))
  have d₃ := li2_dup hi
  rw [h₁] at d₁
  rw [h₂] at d₂
  rw [mul_pow, Complex.I_sq, neg_one_mul] at d₃
  simp only [J9, mul_neg]
  linear_combination d₁ + d₂ + (1/2:ℂ)*d₃

#print axioms dupX
#print axioms dupJ
end BBP.Evaluations.Nine
end

-- AbelDisc.lean
/-! Abel's five-term relation for five arguments in the open unit disc.
We move the first argument on a radial segment. Two affine or quadratic
interpolations keep all arguments in the disc, and right half-plane
bounds fix the logarithms without analytic continuation. -/
noncomputable section
namespace BBP.Evaluations
namespace Abel

private def P (b x : ℂ) := x*(1-b)/(1-x*b)
private def R (b x : ℂ) := b*(1-x)/(1-x*b)
private def G (b x : ℂ) :=
  li2 x + li2 b - li2 (x*b) - li2 (P b x) - li2 (R b x) -
    (Complex.log (1-x) - Complex.log (1-x*b)) *
      (Complex.log (1-b) - Complex.log (1-x*b))

private lemma right {x : ℂ} (h : ‖x‖ < 1) : 0 < (1-x).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt h)

private lemma nz {x : ℂ} (h : ‖x‖ < 1) : 1-x ≠ 0 := by
  intro e
  have hr := right h
  simp [e] at hr

private lemma prod {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.le) hy

theorem logRatio {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Complex.log ((1-x)/(1-y)) = Complex.log (1-x) - Complex.log (1-y) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (right hx)))
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (right hy)))
  have he : Complex.exp (Complex.log (1-x) - Complex.log (1-y)) = (1-x)/(1-y) := by
    rw [Complex.exp_sub, Complex.exp_log (nz hx), Complex.exp_log (nz hy)]
  rw [← he]
  apply Complex.log_exp <;> rw [Complex.sub_im, Complex.log_im, Complex.log_im] <;> linarith

private lemma sqdist (x : ℂ) (t : ℝ) :
    ‖1-(t:ℂ)*x‖^2 = 1-2*t*x.re+t^2*‖x‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private lemma ratio_lt {x y : ℂ} (hy : y ≠ 0) :
    ‖x/y‖ < 1 ↔ 0 < ‖y‖^2 - ‖x‖^2 := by
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hy), one_mul, sub_pos]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg y]

private lemma interpolate (t u v w : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < t^2*u + (1-t)*(1-t+2*t*w) ∧ 0 < t*u + (1-t)*v := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · subst t
    simpa using hv
  have h' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  constructor <;> positivity

set_option maxHeartbeats 1200000 in
private lemma segment {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖P b a‖ < 1) (hr : ‖R b a‖ < 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(t:ℂ)*a‖ < 1 ∧ ‖P b (t*a)‖ < 1 ∧ ‖R b (t*a)‖ < 1 := by
  have hn : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hx : ‖(t:ℂ)*a‖ < 1 := by
    rw [norm_mul,hn]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) ha
  have hd := nz (prod ha hb)
  have he := nz (prod hx hb)
  have hv : 0 < 1 - ‖b‖^2 := by nlinarith [norm_nonneg b]
  have hw : 0 < 1 - (a*b).re := sub_pos.mpr ((Complex.re_le_norm _).trans_lt (prod ha hb))
  have hi := (interpolate t _ _ _ ht ((ratio_lt hd).mp hp) hv hw).1
  have hj := (interpolate t _ _ _ ht ((ratio_lt hd).mp hr) hv hw).2
  have hy (x : ℂ) : ‖1-x‖^2 = 1-2*x.re+‖x‖^2 := by simpa using sqdist x 1
  refine ⟨hx,(ratio_lt he).mpr ?_,(ratio_lt he).mpr ?_⟩
  · rw [mul_assoc,mul_assoc (t:ℂ) a (1-b),sqdist,norm_mul (t:ℂ),hn]
    rw [hy] at hi
    linarith only [hi]
  · rw [mul_assoc,sqdist,norm_mul b,mul_pow,sqdist,norm_mul a,mul_pow]
    rw [hy (a*b), norm_mul b, mul_pow, hy a, norm_mul a, mul_pow] at hj
    linarith only [hj]

private lemma compLi {f : ℂ → ℂ} {x c : ℂ} (hf : HasDerivAt f (f x * c) x)
    (ha : ‖f x‖ < 1) (hn : f x ≠ 0) :
    HasDerivAt (fun t => li2 (f t)) (-Complex.log (1-f x) * c) x := by
  have h := (li2_deriv ha hn).comp x hf
  rw [← mul_assoc, div_mul_cancel₀ _ hn] at h
  exact h

set_option maxHeartbeats 1600000 in
private lemma stationary {b x : ℂ} (hx : ‖x‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖P b x‖ < 1) (hr : ‖R b x‖ < 1) (nx : x ≠ 0) (nb : b ≠ 0) :
    HasDerivAt (G b) 0 x := by
  have hm := prod hx hb
  have hd := nz hm
  have nd := nz hx
  have np : P b x ≠ 0 := div_ne_zero (mul_ne_zero nx (nz hb)) hd
  have nr : R b x ≠ 0 := div_ne_zero (mul_ne_zero nb nd) hd
  have hpl : Complex.log (1-P b x) = Complex.log (1-x) - Complex.log (1-x*b) := by
    rw [← logRatio hx hm]
    congr 1
    unfold P
    rw [eq_div_iff hd,sub_mul,one_mul,div_mul_cancel₀ _ hd]
    ring
  have hrl : Complex.log (1-R b x) = Complex.log (1-b) - Complex.log (1-x*b) := by
    rw [← logRatio hb hm]
    congr 1
    unfold R
    rw [eq_div_iff hd,sub_mul,one_mul,div_mul_cancel₀ _ hd]
    ring
  have di := hasDerivAt_id' x
  have dxb : HasDerivAt (fun y => y*b) b x := by simpa using di.mul_const b
  have dd := dxb.const_sub 1
  have ds := di.const_sub 1
  have dm : HasDerivAt (fun y : ℂ => y*b) (x*b*(1/x)) x := by
    rw [show x*b*(1/x) = b by field_simp]
    exact dxb
  have dp : HasDerivAt (P b) (P b x * (1/x + b/(1-x*b))) x := by
    unfold P
    convert ((di.mul_const (1-b)).div dd hd) using 1
    generalize he : 1-x*b = d
    have hn : d ≠ 0 := he ▸ hd
    field_simp
    ring
  have dr : HasDerivAt (R b) (R b x * (-1/(1-x) + b/(1-x*b))) x := by
    unfold R
    convert ((ds.const_mul b).div dd hd) using 1
    generalize he : 1-x*b = d
    have hn : d ≠ 0 := he ▸ hd
    field_simp
    ring
  have dc := dd.clog (Or.inl (right hm))
  have da := ds.clog (Or.inl (right hx))
  have dlog := (da.sub dc).mul (dc.const_sub (Complex.log (1-b)))
  have dm' := compLi (f := fun y => y*b) dm hm (mul_ne_zero nx nb)
  have hs := (((((li2_deriv hx nx).add_const (li2 b)).sub dm').sub
    (compLi dp hp np)).sub (compLi dr hr nr)).sub dlog
  convert hs using 1
  · rfl
  rw [hpl,hrl]
  simp only [div_eq_mul_inv, Pi.sub_apply]
  ring

set_option maxHeartbeats 1200000 in
private lemma continuous {b x : ℂ} (hx : ‖x‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖P b x‖ < 1) (hr : ‖R b x‖ < 1) : ContinuousAt (G b) x := by
  have hm := prod hx hb
  have hd := nz hm
  have ci : ContinuousAt (fun y : ℂ => y) x := continuousAt_id
  have cb : ContinuousAt (fun _ : ℂ => b) x := continuousAt_const
  have c1 : ContinuousAt (fun _ : ℂ => (1:ℂ)) x := continuousAt_const
  have cm : ContinuousAt (fun y => y*b) x := ci.mul cb
  have cp : ContinuousAt (P b) x := (ci.mul (c1.sub cb)).div (c1.sub cm) hd
  have cr : ContinuousAt (R b) x := (cb.mul (c1.sub ci)).div (c1.sub cm) hd
  have cL : ContinuousAt (fun _ : ℂ => li2 b) x := continuousAt_const
  have cB : ContinuousAt (fun _ : ℂ => Complex.log (1-b)) x := continuousAt_const
  have cD := (c1.sub cm).clog (Or.inl (right hm))
  have cA := (c1.sub ci).clog (Or.inl (right hx))
  exact (((((li2_cont hx).add cL).sub ((li2_cont hm).comp (f := fun y => y*b) cm)).sub
    ((li2_cont hp).comp (f := P b) cp)).sub
    ((li2_cont hr).comp (f := R b) cr)).sub ((cA.sub cD).mul (cB.sub cD))

private theorem along {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖P b a‖ < 1) (hr : ‖R b a‖ < 1) (na : a ≠ 0) (nb : b ≠ 0) (u : ℂ) :
    (u*G b a).re = 0 := by
  let f : ℝ → ℝ := fun s => (u*G b ((s:ℂ)*a)).re
  have h : f 1 = f 0 := by
    apply endpoint (by norm_num)
    · intro t ht
      obtain ⟨hx,hp',hr'⟩ := segment ha hb hp hr ht
      have ct : ContinuousAt (fun s : ℝ => (s:ℂ)*a) t := by fun_prop
      have cg := (continuous hx hb hp' hr').comp (f := fun s : ℝ => (s:ℂ)*a) ct
      have cu : ContinuousAt (fun _ : ℝ => u) t := continuousAt_const
      exact (Complex.continuous_re.continuousAt.comp (cu.mul cg)).continuousWithinAt
    · intro t ht
      obtain ⟨hx,hp',hr'⟩ := segment ha hb hp hr ⟨ht.1.le,ht.2.le⟩
      have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') na
      have dt := ((stationary hx hb hp' hr' hn nb).comp (t:ℂ)
        ((hasDerivAt_id' (t:ℂ)).mul_const a)).const_mul u
      have he := dt.real_of_complex
      rw [zero_mul,mul_zero,Complex.zero_re] at he
      exact he
  have h0 : G b 0 = 0 := by simp [G,P,R,li2_zero]
  simpa [f,h0] using h

theorem vanishing {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖P b a‖ < 1) (hr : ‖R b a‖ < 1) : G b a = 0 := by
  by_cases na : a = 0
  · subst a
    simp [G,P,R,li2_zero]
  by_cases nb : b = 0
  · subst b
    simp [G,P,R,li2_zero]
  apply Complex.ext
  · simpa using along ha hb hp hr na nb 1
  · simpa [Complex.mul_re] using along ha hb hp hr na nb (-Complex.I)

end Abel

theorem abelDisc (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖a*(1-b)/(1-a*b)‖ < 1) (hr : ‖b*(1-a)/(1-a*b)‖ < 1) :
    li2 a + li2 b - li2 (a*b) - li2 (a*(1-b)/(1-a*b)) - li2 (b*(1-a)/(1-a*b)) =
      Complex.log ((1-a)/(1-a*b)) * Complex.log ((1-b)/(1-a*b)) := by
  have hm := Abel.prod ha hb
  rw [Abel.logRatio ha hm, Abel.logRatio hb hm]
  exact sub_eq_zero.mp (Abel.vanishing ha hb hp hr)

#print axioms abelDisc
end BBP.Evaluations
end

-- ReflectionDisc.lean
/-! Euler reflection on the intersection of the two open discs. The
reference value is taken at 1/2 to avoid any boundary evaluation. -/
noncomputable section
namespace BBP.Evaluations
namespace Reflect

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

private theorem constant {f : ℂ → ℂ}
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


private def line (p s : ℂ) := 1/2 + s*(p-1/2)

private lemma inside {p : ℂ} (hp : ‖p‖ < 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖line p t‖ < 1 := by
  have he : line p t = (((1-t)/2:ℝ):ℂ) + (t:ℂ)*p := by
    unfold line
    push_cast
    ring
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ht.2] : 0 ≤ (1-t)/2),abs_of_nonneg ht.1]
  rcases eq_or_lt_of_le ht.1 with e|e
  · rw [← e]
    norm_num
  nlinarith [ht.2,mul_pos e (sub_pos.mpr hp)]

private theorem transport (p : ℂ) (hp : ‖p‖ < 1) (hq : ‖1-p‖ < 1) :
    E p = E (1/2) := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun s => E (line p s)) 0 (t:ℂ) := by
    have hz := inside hp ht
    have hw : ‖1-line p t‖ < 1 := by
      rw [show 1-line p t = line (1-p) t by unfold line; ring]
      exact inside hq ht
    have hd : HasDerivAt (line p) (p-1/2) (t:ℂ) := by
      unfold line
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (p-1/2)).const_add (1/2))
    have hv := (deriv hz hw).comp (t:ℂ) hd
    rw [zero_mul] at hv
    exact hv
  have hv := constant h
  rw [show line p 1 = p by unfold line; ring, show line p 0 = 1/2 by unfold line; ring] at hv
  exact hv

end Reflect

theorem reflectionDisc (p : ℂ) (hp : ‖p‖ < 1) (hq : ‖1-p‖ < 1) :
    li2 p + li2 (1-p) =
      2*li2 (1/2) + Complex.log (1/2)^2 - Complex.log p*Complex.log (1-p) := by
  have he := Reflect.transport p hp hq
  unfold Reflect.E at he
  rw [show (1:ℂ)-1/2=1/2 by norm_num] at he
  linear_combination he

#print axioms reflectionDisc
end BBP.Evaluations
end

-- D9Abel.lean
/-! Abel's identity at (x², −x). The transformed arguments are
1 − x/(1+x)² and −x²/(1+x)². Reflecting the first one keeps
all the remaining logarithms in a single product. -/
noncomputable section
namespace BBP.Evaluations.Nine

private theorem cubicDen (x : ℂ) (h3 : x^3 = 1/2) :
    1 - x^2*(-x) = ((3/2 : ℝ):ℂ) := by
  push_cast
  linear_combination h3

private theorem cubicDenNe (x : ℂ) (h3 : x^3 = 1/2) :
    1 - x^2*(-x) ≠ 0 := by
  rw [cubicDen x h3]
  norm_num

private theorem hForm (x : ℂ) (h3 : x^3 = 1/2) :
    (1-x^2)/(1-x^2*(-x)) = h9a x := by
  have hn : 1+x ≠ 0 := by
    intro e
    have h : x = -1 := by linear_combination e
    rw [h] at h3
    norm_num at h3
  rw [h9a, div_eq_div_iff (cubicDenNe x h3) (pow_ne_zero 2 hn)]
  linear_combination (-2*(1+x))*h3

private theorem pForm (x : ℂ) (h3 : x^3 = 1/2) :
    x^2*(1- -x)/(1-x^2*(-x)) = 1 - h9a x := by
  rw [← hForm x h3]
  have hn := cubicDenNe x h3
  rw [div_eq_iff hn, sub_mul, div_mul_cancel₀ _ hn]
  ring

theorem insideP (x : ℂ) (h3 : x^3 = 1/2) : ‖1 - h9a x‖ < 1 := by
  have hh : ‖x‖^3 = 1/2 := by
    rw [← norm_pow,h3,norm_div,norm_one,
      show (2:ℂ) = ((2:ℕ):ℂ) by norm_num,Complex.norm_natCast]
    norm_num
  have hs : ‖x‖^2 < 3/4 := by
    by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) h 3
    rw [← pow_mul, Nat.mul_comm 2 3, pow_mul,hh] at e
    norm_num at e
  have hu : ‖1+x‖ < 2 := by
    have h := norm_add_le (1:ℂ) x
    rw [norm_one] at h
    linarith [insideX x h3]
  rw [← pForm x h3, cubicDen x h3, sub_neg_eq_add, norm_div, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<3/2),
    div_lt_iff₀ (by norm_num : (0:ℝ)<3/2)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le (sq_nonneg ‖x‖)) (by linarith)

theorem lastAbel (x : ℂ) (h3 : x^3 = 1/2) (he : ‖E9a x‖ < 1) :
    li2 (x^2) + li2 (-x) - li2 (-x^3) - li2 (1-h9a x) - li2 (E9a x) =
      Complex.log (1-(1-h9a x))*Complex.log (1-E9a x) := by
  have hr : -x*(1-x^2)/(1-x^2*(-x)) = E9a x := by
    rw [mul_div_assoc, hForm x h3, h9a,E9a]
    ring
  have hu : (1- -x)/(1-x^2*(-x)) = 1-E9a x := by
    rw [← hr]
    have hn := cubicDenNe x h3
    rw [div_eq_iff hn, sub_mul, div_mul_cancel₀ _ hn]
    ring
  have hx := insideX x h3
  have hs : ‖x^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have h := abelDisc (x^2) (-x) hs (by simpa using hx)
    (by rw [pForm x h3]; exact insideP x h3) (by rwa [hr])
  rw [pForm x h3, hr, hu, hForm x h3, show x^2 * -x = -x^3 by ring] at h
  rw [sub_sub_cancel]
  exact h

theorem lastAbelReflect (x : ℂ) (h3 : x^3 = 1/2) (hh : ‖h9a x‖ < 1)
    (he : ‖E9a x‖ < 1) :
    li2 (x^2) + li2 (-x) - li2 (-x^3) + li2 (h9a x) - li2 (E9a x) =
      2*li2 (1/2) + Complex.log (1/2)^2 +
        Complex.log (h9a x)*(Complex.log (1-E9a x)-Complex.log (1-h9a x)) := by
  have h := lastAbel x h3 he
  rw [sub_sub_cancel] at h
  linear_combination h + reflectionDisc (h9a x) hh (insideP x h3)

#print axioms insideP
#print axioms lastAbel
#print axioms lastAbelReflect
end BBP.Evaluations.Nine
end

-- D9Triple.lean
/-! The three-variable identity on every embedding of the cubic field.
The three pairwise products reduce to x and the two arguments of J(−x/2).
The right-hand side is independent of the chosen cube root. -/
noncomputable section
namespace BBP.Evaluations.Nine

def tripleQ (x : ℂ) : ℂ :=
  Complex.log (-((1+Complex.I)*x^2)) * Complex.log (-((1-Complex.I)*x^2)) +
  Complex.log (-((1-Complex.I)*x^2)) * Complex.log (x^2) +
  Complex.log (x^2) * Complex.log (-((1+Complex.I)*x^2))

private theorem rootSmall {x : ℂ} (hx : x^3 = 1/2) : ‖x‖ < 1 := by
  by_contra! h
  have e : 1 ≤ ‖x‖^3 := by apply one_le_pow₀ h
  rw [← norm_pow, hx, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs] at e
  norm_num at e

theorem d9Triple {x : ℂ} (hx : x^3 = 1/2) :
    2*(li2 ((1+Complex.I)*x^2) + li2 ((1-Complex.I)*x^2)) + 2*li2 (-x^2) -
      li2 x - (li2 (-(1+Complex.I)/2*x) + li2 (-(1-Complex.I)/2*x)) - tripleQ x =
      6*li2 (-1/2) - 3*li2 (1/4) - 3*Complex.log (1/2)^2 := by
  let a := (1+Complex.I)*x^2
  let b := (1-Complex.I)*x^2
  let c := -x^2
  have hab : a*b = x := by
    calc
      _ = (1-Complex.I^2)*x*x^3 := by unfold a b; ring
      _ = x := by rw [Complex.I_sq, hx]; ring
  have hbc : b*c = -(1-Complex.I)/2*x := by
    unfold b c
    linear_combination (-(1-Complex.I)*x)*hx
  have hca : c*a = -(1+Complex.I)/2*x := by
    unfold a c
    linear_combination (-(1+Complex.I)*x)*hx
  have he : a*b + b*c + c*a - 2*a*b*c = 1 := by
    rw [mul_assoc 2 a b, hab, hbc, hca]
    unfold c
    linear_combination 2*hx
  have hlt := rootSmall hx
  have eq : ‖a‖ = ‖b‖ := by
    unfold a b
    rw [norm_mul, norm_mul]
    have e : ‖1+Complex.I‖ = ‖1-Complex.I‖ := by
      simpa [sub_eq_add_neg] using (Complex.norm_conj (1+Complex.I)).symm
    rw [e]
  have ha : ‖a‖ < 1 := by
    have h : ‖a‖ * ‖b‖ < 1 := by rw [← norm_mul, hab]; exact hlt
    rw [← eq] at h
    nlinarith
  have hb : ‖b‖ < 1 := eq ▸ ha
  have hc : ‖c‖ < 1 := by
    rw [show c = -x^2 from rfl, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt (by decide)
  have h := tripleDisc a b c ha hb hc (Triple.tripleSum ha hb hc he)
  rw [hab,hbc,hca,show -c = x^2 by unfold c; ring] at h
  unfold a b c at h
  unfold tripleQ
  linear_combination h

#print axioms d9Triple
end BBP.Evaluations.Nine
end

-- D9Q.lean
/-! Principal logarithms in the quadratic correction on the cubic orbit.
For each argument the shift by π or −π is fixed before logarithms
are taken. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Real

namespace OrbitQ

private def ell (r a : ℝ) : ℂ := (r:ℂ) + (a:ℂ)*Complex.I

private theorem logAt {r a : ℝ} {z : ℂ}
    (h : Complex.exp (ell r a) = z) (hl : -π < a) (hu : a ≤ π) :
    Complex.log z = ell r a := by
  rw [← h]
  apply Complex.log_exp <;> simpa [ell]

private theorem logNeg {r a : ℝ} {z : ℂ} (s : ℝ) (hs : s=π ∨ s= -π)
    (h : Complex.exp (ell r a) = z) (hl : -π < a+s) (hu : a+s ≤ π) :
    Complex.log (-z) = ell r (a+s) := by
  have hπ : Complex.exp ((s:ℂ)*Complex.I) = -1 := by
    rcases hs with rfl|rfl
    · exact Complex.exp_pi_mul_I
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  apply logAt _ hl hu
  rw [show ell r (a+s) = ell r a + (s:ℂ)*Complex.I by
    unfold ell
    push_cast
    ring, Complex.exp_add, h, hπ]
  ring

private theorem gauss (s : ℝ) (hs : s=1 ∨ s= -1) :
    Complex.exp (ell (Real.log 2/2) (s*(π/4))) = 1+(s:ℂ)*Complex.I := by
  let z := 1+(s:ℂ)*Complex.I
  have hz : 0 < z.re := by simp [z]
  have hn : z ≠ 0 := by intro e; rw [e] at hz; exact lt_irrefl _ hz
  have hnorm : ‖z‖^2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hs with rfl|rfl <;> norm_num [z, Complex.mul_re, Complex.mul_im]
  have hr : Real.log ‖z‖ = Real.log 2/2 := by
    have hv := congrArg Real.log hnorm
    rw [Real.log_pow] at hv
    norm_num at hv
    linarith
  have ha : z.arg = s*(π/4) := by
    obtain ⟨lo,hi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    rw [← Real.arctan_tan lo hi, Complex.tan_arg]
    rcases hs with rfl|rfl <;> simp [z, Real.arctan_neg, Real.arctan_one]
  have he : Complex.log z = ell (Real.log 2/2) (s*(π/4)) := by
    apply Complex.ext
    · simpa only [Complex.log_re, ell, Complex.add_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero, Complex.ofReal_re] using hr
    · simpa only [Complex.log_im, ell, Complex.add_im, Complex.mul_I_im,
        Complex.ofReal_im, zero_add, Complex.ofReal_re] using ha
  rw [← he, Complex.exp_log hn]

private theorem orbit_sq (q t : ℝ) (hq : 0 < q)
    (ht : t = 0 ∨ t = 2*π/3 ∨ t = -(2*π/3)) :
    Complex.exp (ell (2*Real.log q) (-t)) =
      ((q:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^2 := by
  have h3 : Complex.exp (3*(t:ℂ)*Complex.I) = 1 := by
    rcases ht with rfl|rfl|rfl
    · simp
    · rw [show 3*((2*π/3:ℝ):ℂ) = 2*(π:ℂ) by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    · rw [show 3*((-(2*π/3):ℝ):ℂ) = -(2*(π:ℂ)) by push_cast; ring,
        neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hl : Complex.exp ((Real.log q:ℝ):ℂ) = q := by
    rw [← Complex.ofReal_exp, Real.exp_log hq]
  rw [show ell (2*Real.log q) (-t) =
        2*((Real.log q:ℂ)+(t:ℂ)*Complex.I) - 3*(t:ℂ)*Complex.I by
    unfold ell
    push_cast
    ring, Complex.exp_sub, h3, div_one, two_mul, Complex.exp_add,
    Complex.exp_add, hl, pow_two]

private theorem side (q t : ℝ) (hq : 0 < q) (hq3 : q^3=1/2)
    (ht : t = 0 ∨ t = 2*π/3 ∨ t = -(2*π/3)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    Complex.exp (ell (Real.log q/2) (s*(π/4)-t)) =
      (1+(s:ℂ)*Complex.I)*((q:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^2 := by
  have hr : Real.log 2 = -3*Real.log q := by
    have e := congrArg Real.log hq3
    rw [Real.log_pow, one_div, Real.log_inv] at e
    norm_num at e
    linarith
  rw [← orbit_sq q t hq ht, ← gauss s hs, ← Complex.exp_add, hr]
  congr 1
  unfold ell
  push_cast
  ring

theorem value (q t : ℝ) (hq : 0 < q) (hq3 : q^3=1/2)
    (ht : t = 0 ∨ t = 2*π/3 ∨ t = -(2*π/3)) :
    tripleQ ((q:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) =
      9*(Real.log q:ℂ)^2/4 + 9*(π:ℂ)^2/16 - 3*(t:ℂ)^2/8 +
        3*(Real.log q:ℂ)*(t:ℂ)*Complex.I/2 := by
  have hp := Real.pi_pos
  have ha := side q t hq hq3 ht 1 (Or.inl rfl)
  have hb := side q t hq hq3 ht (-1) (Or.inr rfl)
  simp only [one_mul, Complex.ofReal_one] at ha
  simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, ← sub_eq_add_neg] at hb
  have hq' := orbit_sq q t hq ht
  unfold tripleQ
  rcases ht with rfl|rfl|rfl
  · rw [logNeg (-π) (Or.inr rfl) ha (by linarith) (by linarith),
        logNeg π (Or.inl rfl) hb (by linarith) (by linarith),
        logAt hq' (by linarith) (by linarith)]
    unfold ell
    push_cast
    linear_combination (-9*(π:ℂ)^2/16)*Complex.I_sq
  · rw [logNeg π (Or.inl rfl) ha (by linarith) (by linarith),
        logNeg π (Or.inl rfl) hb (by linarith) (by linarith),
        logAt hq' (by linarith) (by linarith)]
    unfold ell
    push_cast
    linear_combination (-19*(π:ℂ)^2/48)*Complex.I_sq
  · rw [logNeg (-π) (Or.inr rfl) ha (by linarith) (by linarith),
        logNeg (-π) (Or.inr rfl) hb (by linarith) (by linarith),
        logAt hq' (by linarith) (by linarith)]
    unfold ell
    push_cast
    linear_combination (-19*(π:ℂ)^2/48)*Complex.I_sq

end OrbitQ

theorem tripleQ_arc (q t : ℝ) (hq : 0 < q) (hq3 : q^3=1/2)
    (ht : t = 0 ∨ t = 2*π/3 ∨ t = -(2*π/3)) :
    tripleQ ((q:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) =
      9*(Real.log q:ℂ)^2/4 + 9*(π:ℂ)^2/16 - 3*(t:ℂ)^2/8 +
        3*(Real.log q:ℂ)*(t:ℂ)*Complex.I/2 :=
  OrbitQ.value q t hq hq3 ht

theorem tripleQ_real (q : ℝ) (hq : 0 < q) (hq3 : q^3=1/2) :
    tripleQ q = 9*(Real.log q:ℂ)^2/4 + 9*(π:ℂ)^2/16 := by
  simpa using tripleQ_arc q 0 hq hq3 (Or.inl rfl)

#print axioms tripleQ_arc
#print axioms tripleQ_real
end BBP.Evaluations.Nine
end

-- D9Sum.lean
/-! Elimination of all dilogarithms depending on the cubic embedding. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex

def const9 (q : ℝ) : ℂ :=
  -6*(S9 q + li2 (1/2) + li2 (-(1/2)) + 2*li2 (1/2) + log (1/2)^2 - 2*R9 q) -
    4*(6*li2 (-1/2) - 3*li2 (1/4) - 3*log (1/2)^2)

set_option maxHeartbeats 2200000 in
theorem reduce9 {x : ℂ} {q : ℝ} (h3 : x^3=1/2) (hx : OnArc x)
    (hr : R9 x = R9 q) (hs : S9 x = S9 q) :
    H9 x = const9 q + 12*log x^2 + 6*log 2*log x - 4*tripleQ x := by
  obtain ⟨_,hn,ht,_,_,_,he,_,hh⟩ := arcInside hx
  have nz : x ≠ 0 := by intro e; norm_num [e] at h3
  have aux : 1/(2*x) = x^2 := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) nz)]
    linear_combination -2*h3
  have half (z : ℂ) : z/(2*x) = z*x^2 := by
    rw [← aux, ← mul_div_assoc, mul_one]
  have hd : D9a x = d9a x := by
    rw [D9a, d9a, ← div_div, neg_div, aux]
  have ha := lastAbelReflect x h3 hh he
  obtain ⟨lh,lp⟩ := lastLogs x h3 hn ht hh he
  rw [lh, lp, h3] at ha
  have hj := dupJ x h3
  simp only [J9,mul_neg] at hj
  conv_lhs at hr => unfold R9
  rw [A9,B9,half,half,hd] at hr
  conv_lhs at hs => unfold S9
  rw [h3] at hs
  unfold H9 const9
  have ht3 := d9Triple h3
  have hu := dupX x h3
  linear_combination -4*ht3 + 24*hj + 12*hr - 6*hs - 6*ha - 24*hu

#print axioms reduce9
end BBP.Evaluations.Nine
end

/-! The two nonreal cubic embeddings give the same decrement. -/
noncomputable section
namespace BBP.Evaluations.Nine
open Complex BBP.Evaluations.Cube

private theorem logCube9 {q : ℝ} (hq3 : q^3 = 1/2) :
    3*(Real.log q:ℂ) + log 2 = 0 := by
  have h := congrArg Real.log hq3
  rw [Real.log_pow,one_div,Real.log_inv] at h
  norm_num at h
  have h' : 3*Real.log q + Real.log 2 = 0 := by linarith
  have hh := congrArg Complex.ofReal h'
  rw [ofReal_add,ofReal_mul,ofReal_log (by norm_num : (0:ℝ) ≤ 2),ofReal_zero] at hh
  simpa only [ofReal_ofNat] using hh

set_option maxHeartbeats 1300000 in
theorem orbit9 {q t : ℝ} (hq : 0 < q) (hq3 : q^3=1/2)
    (ht : t = 0 ∨ t = 2*Real.pi/3 ∨ t = -(2*Real.pi/3))
    (hc : ((q:ℂ)*exp ((t:ℂ)*I))^3 = 1/2) :
    H9 ((q:ℂ)*exp ((t:ℂ)*I)) =
      const9 q + 12*(Real.log q:ℂ)^2 + 6*log 2*(Real.log q:ℂ) -
        4*(9*(Real.log q:ℂ)^2/4 + 9*(Real.pi:ℂ)^2/16) - 21*(t:ℂ)^2/2 := by
  have hb : |t| ≤ 2*Real.pi/3 := by
    rcases ht with rfl|rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith [Real.pi_pos]
  obtain ⟨hr,hs⟩ := arcRS hq hq3 hb
  rw [reduce9 hc (onArc hq hq3 hb) hr hs, log_arcX q t hq hb, tripleQ_arc q t hq hq3 ht]
  have hk := logCube9 hq3
  linear_combination 12*(t:ℂ)^2*I_sq + 6*(t:ℂ)*I*hk

theorem both9 {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    H9 (q*w) = H9 (q*w^2) ∧
    H9 q - H9 (q*w) = 14*(Real.pi:ℂ)^2/3 := by
  have c0 : (q:ℂ)^3 = 1/2 := by rw [← ofReal_pow, hq3]; norm_num
  have hp : ((q:ℂ)*w)^3 = 1/2 := by rw [mul_pow,w3,mul_one,c0]
  have hm : ((q:ℂ)*w^2)^3 = 1/2 := by
    rw [mul_pow, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul, w3, one_pow, mul_one, c0]
  have h0 := orbit9 (t:=0) hq hq3 (Or.inl rfl) (by simpa using c0)
  have h1 := orbit9 (t:=2*Real.pi/3) hq hq3 (Or.inr (Or.inl rfl)) (by rwa [← w_exp])
  have h2 := orbit9 (t:=-(2*Real.pi/3)) hq hq3 (Or.inr (Or.inr rfl)) (by rwa [← w2_exp])
  rw [← w_exp] at h1
  rw [← w2_exp] at h2
  rw [ofReal_zero, zero_mul, exp_zero, mul_one] at h0
  rw [h0,h1,h2]
  push_cast
  constructor <;> ring

#print axioms orbit9
#print axioms both9
end BBP.Evaluations.Nine
end

/-! Exact evaluation of the normalized degree-two length-120 series. -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform BBP.Evaluations.Nine

theorem d9_sum : HasSum (term 2 1048576 120 coefD9) ((2:ℝ)^(1/3:ℝ)*Real.pi^2) := by
  have h3 : q9^3 = 1/2 := by
    unfold q9
    rw [inv_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  obtain ⟨ha,hb⟩ := both9 (q:=q9) (by unfold q9; positivity) h3
  exact d9_of_difference ha hb

#print axioms d9_sum
end BBP.Evaluations
end

-- D10Sum.lean
/-! The common cubic evaluation determines the D10 series. -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform BBP.Evaluations.Nine

theorem d10_sum : HasSum (term 2 1048576 120 coefD10) ((2:ℝ)^(2/3:ℝ)*Real.pi^2) := by
  have hq : 0 < q9 := by unfold q9; positivity
  have h3 : q9^3 = 1/2 := by
    unfold q9
    rw [inv_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  obtain ⟨ha,hb⟩ := both9 hq h3
  have h := d10_of_difference hq h3 ha hb
  rw [q9, inv_inv] at h
  rw [show (2/3:ℝ) = (1/3:ℝ)*((2:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact h

#print axioms d10_sum
end BBP.Evaluations
end

-- DegreeTwo.lean
/-!
# Ten exact degree-two BBP sums

All coefficient functions include the rational prefactor in Appendix C.
The first block starts at n = 0 and the offset j ranges from 1 through L.
-/
namespace BBP.Evaluations
open Real BBP.Transform

theorem degree_two_catalogue :
    HasSum (term 2 64 6 coefD1) (π^2) ∧
    HasSum (term 2 16 8 coefD2) (π^2) ∧
    HasSum (term 2 729 12 coefD3) (π^2) ∧
    HasSum (term 2 (4096/729) 12 coefD4) (π^2) ∧
    HasSum (term 2 (531441/4096) 24 coefD5) (π^2) ∧
    HasSum (term 2 (-64) 12 coefD6) (π^2) ∧
    HasSum (term 2 (-1024) 20 d7) (π^2) ∧
    HasSum (term 2 1048576 120 coefD8) (π^2) ∧
    HasSum (term 2 1048576 120 coefD9) ((2:ℝ)^(1/3:ℝ)*π^2) ∧
    HasSum (term 2 1048576 120 coefD10) ((2:ℝ)^(2/3:ℝ)*π^2) :=
  ⟨d1_sum, d2_sum, d3_sum, d4_sum, d5_sum, d6_sum, d7_sum, d8_sum, d9_sum, d10_sum⟩

#print axioms degree_two_catalogue
end BBP.Evaluations

