import CubicDisc
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Bloch--Wigner function on the closed disc -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex Filter Topology
set_option maxHeartbeats 2200000

def R (z : ℂ) := Real.log ‖z‖
def D (z : ℂ) := (li2 z).im + R z * (log (1-z)).im

private theorem product_zero : ContinuousAt (fun z : ℂ => R z * (log (1-z)).im) 0 := by
  have h : Tendsto (fun t : ℝ => Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1)
  rw [continuousAt_iff_punctured_nhds]
  have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_norm_nhdsNE_zero
  have hs := ((h.comp ht).abs.mul_const (3/2:ℝ))
  simp only [Function.comp_def,abs_zero,zero_mul] at hs
  simp only [R,norm_zero,Real.log_zero,zero_mul]
  apply squeeze_zero_norm' _ hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with z hz
  have hv : ‖-z‖ ≤ 1/2 := by simpa using (le_of_lt (Metric.mem_ball.mp hz))
  have hl := Complex.norm_log_one_add_half_le_self hv
  rw [norm_neg,← sub_eq_add_neg] at hl
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg z),mul_assoc,mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hl) (abs_nonneg _)

private theorem product_one : ContinuousAt (fun z : ℂ => R z * (log (1-z)).im) 1 := by
  have h : ContinuousAt R 1 := continuousAt_id.norm.log (by simp)
  have hs := (h.tendsto.abs.mul_const Real.pi)
  simp only [R,norm_one,Real.log_one,abs_zero,zero_mul] at hs
  rw [ContinuousAt]
  simp only [R,norm_one,Real.log_one,zero_mul]
  apply squeeze_zero_norm' _ hs
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs,abs_mul,Complex.log_im]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _))

theorem D_cont : ContinuousOn D {z : ℂ | ‖z‖ ≤ 1} := by
  refine (continuous_im.comp_continuousOn closed_cont).add (continuousOn_of_forall_continuousAt ?_)
  intro z hz
  by_cases hn : z=0
  · rw [hn]; exact product_zero
  by_cases ho : z=1
  · rw [ho]; exact product_one
  have ha : ContinuousAt R z := continuousAt_id.norm.log (by simpa using hn)
  exact ha.mul (((continuousAt_const.sub continuousAt_id).clog (Or.inl (right hz ho))).im)

private theorem derive_R {f : ℂ → ℂ} {u : ℂ} {t : ℝ}
    (h : HasDerivAt f u (t:ℂ)) (hn : f t ≠ 0) :
    HasDerivAt (fun r : ℝ => R (f r)) (u/f t).re t := by
  have hc := (h.div_const (f t)).clog (by rw [div_self hn]; exact Or.inl (by simp))
  rw [div_self hn,div_one] at hc
  apply (hc.real_of_complex.add_const (R (f t))).congr_of_eventuallyEq
  filter_upwards [h.comp_ofReal.continuousAt.eventually_ne hn] with r hr
  simp only [R,log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

def differential (z v : ℂ) : ℝ :=
  R z * (-v/(1-z)).im - R (1-z)*(v/z).im

theorem derive_D {f : ℂ → ℂ} {u : ℂ} {t : ℝ}
    (h : HasDerivAt f u (t:ℂ)) (hd : ∀ᶠ r : ℝ in 𝓝 t, ‖f r‖ ≤ 1)
    (hn : f t ≠ 0) (ho : f t ≠ 1) :
    HasDerivAt (fun r : ℝ => D (f r)) (differential (f t) u) t := by
  have hz := hd.self_of_nhds
  obtain ⟨g,hg,he⟩ := local_deriv hz hn ho
  have hl := imag_deriv ((h.const_sub 1).clog (Or.inl (right hz ho)))
  have hq := imag_deriv (hg.comp (t:ℂ) h)
  have hk := hq.add ((derive_R h hn).mul hl)
  refine (hk.congr_of_eventuallyEq (f₁:=fun r : ℝ => D (f r)) ?_).congr_deriv ?_
  · filter_upwards [hd,h.comp_ofReal.continuousAt.eventually he] with r hr er
    simp [D,er hr]
  rw [show -log (1-f t)/f t*u = -log (1-f t)*(u/f t) by ring,
    Complex.mul_im,neg_re,neg_im,log_re]
  unfold differential R
  ring

#print axioms D_cont
#print axioms derive_D
end BBP.Bloch
end
