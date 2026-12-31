import SharpBasis

/-! Disc identity from the degree-two package. The four indicated modules
are included verbatim apart from their import lines. -/

-- BBP_DegreeTwo/lean/PairGeometry.lean

/-! Rational parametrization of the two intersections. -/
noncomputable section
namespace BBP.Evaluations
open Complex

def pt (k : ℝ) (t : ℂ) : ℂ := t * (k + I) / (1 + I*t)
def rad (k : ℝ) (t : ℂ) : ℂ := t^2*(1+(k:ℂ)^2)/(1+t^2)
def qpair (k t : ℝ) : ℝ := t^2*(1+k^2)/(1+t^2)
theorem rad_cast (k t : ℝ) : rad k t = ↑(qpair k t) := by
  simp [rad, qpair]

theorem pnz (t : ℝ) : 1 + I * (t:ℂ) ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  norm_num at this

theorem qnz (t : ℝ) : 1+(t:ℂ)^2 ≠ 0 := by
  exact_mod_cast (show (1:ℝ)+t^2 ≠ 0 by positivity)

theorem pnorm (k t : ℝ) : ‖pt k t‖^2 = qpair k t := by
  rw [pt, norm_div, norm_mul, div_pow, mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm]
  norm_num [qpair, normSq_apply, mul_re, mul_im]
  ring

theorem insidePair {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hkt : k*t < 1) :
    ‖pt k t‖ < 1 ∧ ‖pt (-k) t‖ < 1 ∧ ‖rad k t‖ < 1 ∧ qpair k t < 1 := by
  have h : qpair k t < 1 := by
    rw [qpair, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hkt) (show 0 < 1+k*t by positivity)]
  have hp : ‖pt (-k) t‖ ^ 2 = qpair k t := by rw [pnorm, qpair, neg_sq, qpair]
  have hq : 0 ≤ qpair k t := by unfold qpair; positivity
  refine ⟨by nlinarith [pnorm k t], by nlinarith, ?_,h⟩
  rwa [rad_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]

theorem pairArg (k t : ℝ) (h : k*t < 1) :
    (1 - pt k t).arg = -Real.arctan t := by
  have e : 1 - pt k t = (↑((1-k*t)/(1+t^2) : ℝ) : ℂ) * (1-I*t) := by
    rw [pt]
    push_cast
    have eh : (1+I*(t:ℂ))*(1-I*t) = 1+(t:ℂ)^2 := by
      linear_combination -(t:ℂ)^2 * I_sq
    rw [div_mul_eq_mul_div, eq_div_iff (qnz t), ← eh, ← mul_assoc,
      sub_mul, div_mul_cancel₀ _ (pnz t)]
    ring
  rw [e, Complex.arg_ofReal_mul (div_pos (sub_pos.mpr h) (by positivity))]
  obtain ⟨ha,hb⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (1-I*(t:ℂ)).re by simp)))
  rw [← Real.arctan_tan ha hb, Complex.tan_arg]
  simp

theorem pairLog (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) (hkt : k*t < 1) :
    log (1 - pt k t) + log (1 - pt (-k) t) =
      ↑(Real.log (1-qpair k t)) - 2*↑(Real.arctan t)*I := by
  have hm : (1 - pt k t)*(1 - pt (-k) t) =
      ↑(1-qpair k t : ℝ) * ((1-I*t)/(1+I*t)) := by
    rw [← show (1:ℂ)-rad k t = ↑(1-qpair k t : ℝ) by rw [rad_cast]; simp]
    unfold pt rad
    push_cast
    field_simp [pnz t, qnz t]
    ring_nf
    grind [I_sq]
  have hn : ‖(1 - pt k t)*(1 - pt (-k) t)‖ = 1-qpair k t := by
    have e : ‖1-I*t‖ = ‖1+I*t‖ := by
      simpa [sub_eq_add_neg] using (Complex.norm_conj (1+I*(t:ℂ)))
    rw [hm, norm_mul, norm_div, e, div_self (norm_ne_zero_iff.mpr (pnz t)), mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (insidePair hk ht hkt).2.2.2)]
  have h₀ := mul_nonneg hk ht
  have hn₀ : ‖1 - pt k t‖ * ‖1 - pt (-k) t‖ ≠ 0 := by
    rw [← norm_mul, hn]; exact (sub_pos.mpr (insidePair hk ht hkt).2.2.2).ne'
  apply Complex.ext
  · simp only [add_re, log_re, sub_re, ofReal_re, mul_I_re, neg_zero,
      mul_im, ofReal_im, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, sub_zero]
    rw [← Real.log_mul (left_ne_zero_of_mul hn₀) (right_ne_zero_of_mul hn₀), ← norm_mul, hn]
  · rw [add_im, log_im, log_im, pairArg k t hkt, pairArg (-k) t (by nlinarith)]
    simp only [sub_im, ofReal_im, mul_I_im, mul_re, ofReal_re, ofReal_im]
    norm_num [-Complex.ofReal_arctan]
    ring

#print axioms pairLog
end BBP.Evaluations
end

-- BBP_DegreeTwo/lean/Dilog.lean

/-! The dilogarithm in the open unit disc. Differentiation uses a geometric
majorant on a larger open disc with radius strictly below one. -/

noncomputable section
namespace BBP.Evaluations

/-- The extra summand at zero vanishes by the division convention. -/
def li2 (z : ℂ) : ℂ := ∑' m : ℕ, z^m / (m:ℂ)^2

theorem li2_sum {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z^m / (m:ℂ)^2) (li2 z) := by
  unfold li2
  apply Summable.hasSum
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) h) ?_
  intro m
  by_cases hm : m = 0
  · subst m
    simp
  rw [norm_div, norm_pow, norm_pow]
  refine div_le_self (pow_nonneg (norm_nonneg z) m) ?_
  apply one_le_pow₀
  rw [Complex.norm_natCast]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm

theorem li2_zero : li2 0 = 0 := by
  have h : (fun m : ℕ => (0:ℂ)^m / (m:ℂ)^2) = fun _ => 0 := by
    funext m
    cases m <;> simp
  rw [li2, h, tsum_zero]

set_option maxHeartbeats 1800000 in
private theorem li2_inner {z : ℂ} (h : ‖z‖ < 1) :
    HasDerivAt li2 (∑' m : ℕ, z^(m-1) / (m:ℂ)) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between h
  have hr₀ := (norm_nonneg z).trans hzr.le
  have hu : Summable (fun m : ℕ => r^(m-1)) := by
    apply (summable_nat_add_iff 1).mp
    simpa using summable_geometric_of_lt_one hr₀ hr
  have hd (m : ℕ) (x : ℂ) (_ : x ∈ Metric.ball (0:ℂ) r) :
      HasDerivAt (fun w : ℂ => w^m / (m:ℂ)^2) (x^(m-1) / (m:ℂ)) x := by
    by_cases hm : m = 0
    · subst m
      simpa using (hasDerivAt_const x (0:ℂ))
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    convert (hasDerivAt_pow m x).div_const ((m:ℂ)^2) using 1
    field_simp
  have hb (m : ℕ) (x : ℂ) (hx : x ∈ Metric.ball (0:ℂ) r) :
      ‖x^(m-1) / (m:ℂ)‖ ≤ r^(m-1) := by
    by_cases hm : m = 0
    · subst m
      simp
    rw [norm_div, norm_pow, Complex.norm_natCast]
    refine (div_le_self (pow_nonneg (norm_nonneg x) _) ?_).trans ?_
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    · apply pow_le_pow_left₀ (norm_nonneg x)
      simpa using (Metric.mem_ball.mp hx).le
  have hz : z ∈ Metric.ball (0:ℂ) r := by simpa [Metric.mem_ball] using hzr
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun m : ℕ => fun x : ℂ => x^m / (m:ℂ)^2)
    (g' := fun m : ℕ => fun x : ℂ => x^(m-1) / (m:ℂ))
    hu Metric.isOpen_ball (convex_ball _ _).isPreconnected hd hb hz (li2_sum h).summable hz

theorem li2_cont {z : ℂ} (h : ‖z‖ < 1) : ContinuousAt li2 z :=
  (li2_inner h).continuousAt

theorem li2_deriv {z : ℂ} (h : ‖z‖ < 1) (hz : z ≠ 0) :
    HasDerivAt li2 (-Complex.log (1-z)/z) z := by
  have hv : HasSum (fun m : ℕ => z^(m-1) / (m:ℂ)) (-Complex.log (1-z)/z) := by
    refine ((Complex.hasSum_taylorSeries_neg_log h).div_const z).congr_fun ?_
    intro m
    cases m with
    | zero => simp
    | succ m =>
        rw [pow_succ, Nat.succ_sub_one, div_right_comm, mul_div_cancel_right₀ _ hz]
  rw [← hv.tsum_eq]
  exact li2_inner h

#print axioms li2_sum
#print axioms li2_zero
#print axioms li2_cont
#print axioms li2_deriv
end BBP.Evaluations
end

-- BBP_DegreeTwo/lean/Endpoints.lean

namespace BBP.Evaluations
theorem endpoint {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn f (Set.Icc 0 b))
    (hd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f 0 t) : f b = f 0 := by
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hb hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hb.ne'))

#print axioms endpoint
end BBP.Evaluations

-- BBP_DegreeTwo/lean/Paired.lean

/-! A two-point dilogarithm identity obtained by differentiating inside
the open disc. Both angular specializations use the same path. -/
noncomputable section
namespace BBP.Evaluations
open Complex
set_option maxHeartbeats 1300000

private def mu (t : ℝ) : ℂ := ↑(1/(t*(1+t^2)) : ℝ)

private theorem ptDer (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (pt k) (pt k t * ((1-I*t)*mu t)) (t:ℂ) := by
  have di := hasDerivAt_id' (t:ℂ)
  have dn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have dh : ((1:ℂ)+I*t)*(1-I*t) = 1+(t:ℂ)^2 := by
    linear_combination -(t:ℂ)^2*I_sq
  have hc := (di.mul_const ((k:ℂ)+I)).div ((di.const_mul I).const_add 1) (pnz t)
  have he : pt k t * ((1-I*t)*mu t) =
      (1*((k:ℂ)+I)*(1+I*t)-(t:ℂ)*(k+I)*(I*1))/(1+I*t)^2 := by
    have em : (1-I*(t:ℂ))*mu t = 1/((t:ℂ)*(1+I*t)) := by
      unfold mu
      push_cast
      rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero dn (qnz t))
        (mul_ne_zero dn (pnz t)), ← dh]
      ring
    rw [em,pt,div_mul_div_comm,div_eq_div_iff
      (mul_ne_zero (pnz t) (mul_ne_zero dn (pnz t))) (pow_ne_zero 2 (pnz t))]
    ring
  rw [he]
  exact hc

private theorem radDer (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (rad k) (rad k t * (2 * mu t)) (t:ℂ) := by
  have dn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have dc := hasDerivAt_pow 2 (t:ℂ)
  have hc := (dc.mul_const (1+(k:ℂ)^2)).div (dc.const_add 1) (qnz t)
  convert hc using 1
  · rfl
  unfold rad mu
  push_cast
  rw [← mul_div_assoc, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (qnz t) (mul_ne_zero dn (qnz t))) (pow_ne_zero 2 (qnz t))]
  ring

private theorem ptLi (k t : ℝ) (ht : 0 < t) (h : ‖pt k t‖ < 1) :
    HasDerivAt (fun x : ℂ => li2 (pt k x))
      (-log (1-pt k t)*((1-I*t)*mu t)) (t:ℂ) := by
  have hp : pt k t ≠ 0 := by
    apply div_ne_zero _ (pnz t)
    apply mul_ne_zero (ofReal_ne_zero.mpr ht.ne')
    intro e
    have := congrArg im e
    norm_num at this
  have d := (li2_deriv h hp).comp (t:ℂ) (ptDer k t ht)
  rw [← mul_assoc, div_mul_cancel₀ _ hp] at d
  exact d

private def delta (k : ℝ) (t : ℂ) :=
  li2 (pt k t) + li2 (pt (-k) t) - li2 (rad k t)/2

private theorem deltaDer (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t) (hkt : k*t < 1) :
    HasDerivAt (delta k)
      (-(↑(Real.log (1-qpair k t)) - 2*↑(Real.arctan t)*I)*((1-I*t)*mu t) +
        ↑(Real.log (1-qpair k t))*mu t) (t:ℂ) := by
  obtain ⟨ha,hb,hc,hd⟩ := insidePair hk ht.le hkt
  have hr : rad k t ≠ 0 := by
    rw [rad_cast]
    exact ofReal_ne_zero.mpr (by unfold qpair; positivity)
  have de := (li2_deriv hc hr).comp (t:ℂ) (radDer k t ht)
  have he : log (1-rad k t) = ↑(Real.log (1-qpair k t)) := by
    rw [rad_cast, ofReal_log (by linarith), ofReal_sub, ofReal_one]
  rw [← mul_assoc, div_mul_cancel₀ _ hr, he] at de
  have dv := ((ptLi k t ht ha).add (ptLi (-k) t ht hb)).sub (de.div_const 2)
  rw [← pairLog k t hk ht.le hkt]
  apply HasDerivAt.congr_deriv dv
  ring

private theorem deltaCont (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) (hkt : k*t < 1) :
    ContinuousAt (delta k) (t:ℂ) := by
  obtain ⟨ha,hb,hc,_⟩ := insidePair hk ht hkt
  have cp (a : ℝ) : ContinuousAt (pt a) (t:ℂ) := by
    unfold pt
    have di := hasDerivAt_id' (t:ℂ)
    exact ((di.mul_const ((a:ℂ)+I)).div ((di.const_mul I).const_add 1) (pnz t)).continuousAt
  have cq : ContinuousAt (rad k) (t:ℂ) := by
    unfold rad
    have dc := hasDerivAt_pow 2 (t:ℂ)
    exact ((dc.mul_const (1+(k:ℂ)^2)).div (dc.const_add 1) (qnz t)).continuousAt
  exact (((li2_cont ha).comp (f := pt k) (cp k)).add
    ((li2_cont hb).comp (f := pt (-k)) (cp (-k)))).sub
      (((li2_cont hc).comp (f := rad k) cq).div_const 2)

theorem paired (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t) (hkt : k*t < 1) :
    (li2 (pt k t) + li2 (pt (-k) t)).re - (li2 (rad k t)).re / 2 = (Real.arctan t)^2 := by
  let f : ℝ → ℝ := fun x => (delta k x).re - (Real.arctan x)^2
  have h : f t = f 0 := by
    apply endpoint ht
    · intro x hx
      have hd := deltaCont k x hk hx.1 ((mul_le_mul_of_nonneg_left hx.2 hk).trans_lt hkt)
      have hr : ContinuousAt (fun y : ℝ => (delta k y).re) x :=
        continuous_re.continuousAt.comp (hd.comp (f := Complex.ofReal) continuous_ofReal.continuousAt)
      exact (hr.sub (Real.continuous_arctan.continuousAt.pow 2)).continuousWithinAt
    · intro x hx
      have hd := (deltaDer k x hk hx.1
        ((mul_le_mul_of_nonneg_left hx.2.le hk).trans_lt hkt)).real_of_complex
      apply HasDerivAt.congr_deriv (hd.sub ((Real.hasDerivAt_arctan x).pow 2))
      simp only [mu, add_re, sub_re, mul_re, mul_im, sub_im, neg_re, neg_im,
        ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, re_ofNat, im_ofNat]
      have hx' := hx.1
      norm_num
      field_simp
      ring
  have h0 : f 0 = 0 := by simp [f, delta, pt, rad, li2_zero]
  rw [h0] at h
  have hh := sub_eq_zero.mp h
  simpa only [delta, sub_re, div_ofNat_re] using hh

theorem pairedHalf :
    2*(li2 ((1+I)/2)).re - (li2 (1/2)).re/2 = Real.pi^2/16 := by
  have hp : pt 0 ((1:ℝ):ℂ) = (1+I)/2 := by
    rw [pt, div_eq_iff (pnz 1)]
    push_cast
    linear_combination (-1/2:ℂ) * I_sq
  have h := paired 0 1 le_rfl one_pos (by norm_num)
  rw [neg_zero,hp,show rad 0 ((1:ℝ):ℂ) = 1/2 by norm_num [rad],
    Real.arctan_one,add_re] at h
  linear_combination h

#print axioms paired
#print axioms pairedHalf
end BBP.Evaluations
end

-- Real part lemma from BBP_DegreeTwo/lean/D5Block.lean
noncomputable section
namespace BBP.Evaluations
theorem li2_real_sum {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (z^m).re / (m:ℝ)^2) (li2 z).re := by
  have t := (li2_sum h).map Complex.reCLM Complex.reCLM.continuous
  rw [Complex.reCLM_apply] at t
  refine t.congr_fun ?_
  intro m
  simp only [Function.comp_apply, Complex.reCLM_apply, div_eq_mul_inv]
  rw [show (m:ℂ)^2 = (((m:ℝ)^2 : ℝ):ℂ) by simp,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

end BBP.Evaluations
end
