import AbelDiff
import AbelCircle

/-! Explicit local representatives across the cut. The exterior chart uses
inversion. Its derivative and value agree with the interior chart at the
unit circle. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations Filter Topology
open scoped Real
set_option maxHeartbeats 1400000

def O (z v : ℂ) := -li2 (1/z) - (π:ℂ)^2/6 - (v-log (1-1/z))^2/2

lemma inv_nonzero {z : ℂ} (ho : 1-z ≠ 0) : 1-1/z ≠ 0 := by
  intro h
  have h' : 1/z = 1 := (sub_eq_zero.mp h).symm
  rw [one_div,inv_eq_one] at h'
  exact ho (by rw [h',sub_self])

theorem F_inner {z : ℂ} (hz : ‖z‖ ≤ 1) : F z = li2 z := by simp [F,hz]

theorem F_outer {z : ℂ} (hz : 1 ≤ ‖z‖) (ho : 1-z ≠ 0) : F z = O z (log (1-z)) := by
  rcases hz.eq_or_lt with e | h
  · rw [F_inner e.symm.le,O]
    linear_combination circle e.symm ho
  simp [F, O, not_le_of_gt h]

theorem inversion {z : ℂ} (hn : z ≠ 0) (ho : 1-z ≠ 0) :
    F z + F (1/z) = -(π:ℂ)^2/6 - (log (1-z)-log (1-1/z))^2/2 := by
  rcases le_total 1 ‖z‖ with h|h
  · rw [F_outer h ho,F_inner (by simpa [one_div] using inv_le_one_of_one_le₀ h),O]
    ring
  have hi : 1 ≤ ‖1/z‖ := by
    simpa [one_div] using one_le_inv₀ (norm_pos_iff.mpr hn) |>.mpr h
  rw [F_inner h,F_outer hi (inv_nonzero ho),O,one_div_one_div]
  ring

lemma outer_shift {z v : ℂ} (hz : 1 ≤ ‖z‖) (hn : z ≠ 0) (ho : 1-z ≠ 0)
    (hv : exp v = 1-z) : q (O z v) = q (liftF z v) := by
  apply q_trans
  rw [liftF,F_outer hz ho]
  let c := log (1-z)
  let d := log (1-1/z)
  have hsmall : Small (c-d-log z) := by
    have he : exp (c-d) = exp (log z + π*I) := by
      rw [exp_add,exp_log hn,exp_pi_mul_I,mul_neg_one]
      exact exp_ratio hn ho
    convert (small_exp he).add small_pi using 1
    ring
  have h : Small (c-v) := small_log hv
  rw [show O z v - (O z (log (1-z)) + log z * (log (1-z) - v)) =
      (c-d-log z)*(c-v)-(c-v)^2/2 by unfold O c d;ring,
    map_sub,hsmall.product h,h.square,sub_zero]

lemma inv_disc {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖1/z‖ ≤ 1 := by
  simpa [one_div] using inv_le_one_of_one_le₀ hz

lemma dO {f v : ℂ → ℂ} {x m : ℂ} (df : HasDerivAt f m x)
    (dv : HasDerivAt v (-m/(1-f x)) x) (hn : f x ≠ 0) (ho : 1-f x ≠ 0)
    (hz : 1 ≤ ‖f x‖) :
    HasDerivWithinAt (fun t => O (f t) (v t)) (-v x / f x * m)
      {t | 1 ≤ ‖f t‖} x := by
  have h := inv_disc hz
  have ni := one_div_ne_zero hn
  have hi := (sub_ne_zero.mp (inv_nonzero ho)).symm
  have di := (hasDerivAt_const x (1:ℂ)).div df hn
  have dc := (di.const_sub 1).clog (Or.inl (BBP.Bloch.right h hi))
  obtain ⟨g,hg,hg'⟩ := BBP.Bloch.local_deriv h ni hi
  have ds := ((((hg.comp x di).neg.sub_const ((π:ℂ)^2/6))).sub
    (((dv.sub dc).pow 2).div_const 2))
  have d : HasDerivAt (fun t => -g (1/f t) - (π:ℂ)^2/6 -
      (v t - log (1-1/f t))^2/2) (-v x / f x * m) x := by
    apply ds.congr_deriv
    simp only [Pi.sub_apply,Pi.div_apply]
    generalize log (1-1/f x) = w
    rw [show 1-1/f x = -(1-f x)/f x by field_simp;ring]
    field_simp
    ring
  apply d.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (di.continuousAt.eventually hg'),
      self_mem_nhdsWithin] with t ht ht'
    have hw : g (1/f t) = li2 (1/f t) := ht (inv_disc ht')
    simp only [O,hw]
  simp only [O,hg'.self_of_nhds h]


lemma dF {z : ℂ} (hn : z ≠ 0) (ho : 1-z ≠ 0) (hs : 1-z ∈ slitPlane) :
    HasDerivAt F (-log (1-z)/z) z := by
  by_cases hh : ‖z‖ < 1
  · apply (li2_deriv hh hn).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hh)] with t ht
    exact F_inner (le_of_lt ht)
  have hz := le_of_not_gt hh
  have d := dO (hasDerivAt_id' z) (((hasDerivAt_id' z).const_sub 1).clog hs) hn ho hz
  rw [mul_one] at d
  have do' : HasDerivWithinAt F (-log (1-z)/z) {t : ℂ | 1 ≤ ‖t‖} z := by
    apply d.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((continuousAt_const.sub continuousAt_id).eventually
          (isOpen_ne.eventually_mem ho))] with t ht ht'
      exact F_outer ht ht'
    exact F_outer hz ho
  rcases hz.eq_or_lt with e|h
  · obtain ⟨g,hg,hg'⟩ := BBP.Bloch.local_deriv e.symm.le hn (sub_ne_zero.mp ho).symm
    have di : HasDerivWithinAt F (-log (1-z)/z) {t : ℂ | ‖t‖ ≤ 1} z := by
      apply hg.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hg'] with t ht ht'
        exact (F_inner ht).trans (ht' ht).symm
      exact (F_inner e.symm.le).trans (hg'.self_of_nhds e.symm.le).symm
    apply (di.union do').hasDerivAt
    exact Filter.Eventually.of_forall fun t => le_total ‖t‖ 1
  exact do'.hasDerivAt ((continuousAt_id.norm.eventually (lt_mem_nhds h)).mono fun _ ha => le_of_lt ha)

theorem branch {f m v : ℂ → ℂ} {x : ℂ} (hn : f x ≠ 0) (ho : 1-f x ≠ 0)
    (df : ∀ᶠ t in 𝓝 x, HasDerivAt f (m t) t)
    (dv : ∀ᶠ t in 𝓝 x, exp (v t) = 1-f t ∧ HasDerivAt v (-(m t)/(1-f t)) t) :
    ∃ g : ℂ → ℂ, ∀ᶠ t in 𝓝 x, q (g t) = q (liftF (f t) (v t)) ∧
      HasDerivAt g (-v t / f t * m t) t := by
  have hn' := df.self_of_nhds.continuousAt.eventually (isOpen_ne.eventually_mem hn)
  have ho' := (df.self_of_nhds.continuousAt.const_sub 1).eventually
    (isOpen_ne.eventually_mem ho)
  by_cases hz : ‖f x‖ ≤ 1
  · obtain ⟨u,hu⟩ := local_log df hn
    have hsl : 1-f x ∈ slitPlane := Or.inl (BBP.Bloch.right hz (sub_ne_zero.mp ho).symm)
    have hs := (df.self_of_nhds.continuousAt.const_sub 1).eventually
      (isOpen_slitPlane.eventually_mem hsl)
    refine ⟨fun t => F (f t) + u t*(log (1-f t)-v t),?_⟩
    filter_upwards [df,dv,hu,hs,hn',ho'] with t h ht he hslit hn₀ ho₀
    constructor
    · apply q_trans
      rw [liftF, add_sub_add_left_eq_sub, ← sub_mul]
      simpa only [neg_sub] using (small_log he.1).neg.product (small_log ht.1)
    have hd := ((dF hn₀ ho₀ hslit).comp t h).add
      (he.2.mul (((h.const_sub 1).clog hslit).sub ht.2))
    apply hd.congr_deriv
    simp only [Pi.sub_apply]
    ring
  refine ⟨fun t => O (f t) (v t),?_⟩
  filter_upwards [df,dv,hn',ho',df.self_of_nhds.continuousAt.norm.eventually
      (lt_mem_nhds (lt_of_not_ge hz))] with t h ht hn₀ ho₀ houter
  exact ⟨outer_shift (le_of_lt houter) hn₀ ho₀ ht.1,
    (dO h ht.2 hn₀ ho₀ (le_of_lt houter)).hasDerivAt
      ((h.continuousAt.norm.eventually (lt_mem_nhds houter)).mono fun _ ha => le_of_lt ha)⟩

end BBP.Abel
end
