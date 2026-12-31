import CubicMoments
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex Filter Topology
set_option maxHeartbeats 2600000


theorem major (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z^n/(n:ℂ)^2‖ ≤ 1/(n:ℝ)^2 := by
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)

theorem closed_sum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z^n/(n:ℂ)^2) (li2 z) :=
  (Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    (fun n => major n hz)).hasSum

theorem closed_cont : ContinuousOn li2 {z : ℂ | ‖z‖ ≤ 1} :=
  continuousOn_tsum (f:=fun (n : ℕ) (z : ℂ) => z^n/(n:ℂ)^2)
    (fun n => (by fun_prop : Continuous (fun z : ℂ => z^n/(n:ℂ)^2)).continuousOn)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) (fun n _ hz => major n hz)

theorem right {z : ℂ} (hz : ‖z‖ ≤ 1) (ho : z ≠ 1) : 0 < (1-z).re := by
  rw [sub_re,one_re]
  have h := (re_le_norm z).trans hz
  by_contra! hn
  have he : z.re = 1 := by linarith
  have hs : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  rw [Complex.sq_norm,normSq_apply,he] at hs
  exact ho (Complex.ext he (by rw [one_im]; nlinarith))

theorem imag_deriv {f : ℂ → ℂ} {u : ℂ} {t : ℝ} (h : HasDerivAt f u (t:ℂ)) :
    HasDerivAt (fun r : ℝ => (f (r:ℂ)).im) u.im t := by
  simpa [Complex.mul_re] using (h.mul_const (-I)).real_of_complex

theorem local_deriv {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : z ≠ 0) (ho : z ≠ 1) :
    ∃ g : ℂ → ℂ, HasDerivAt g (-log (1-z)/z) z ∧
      ∀ᶠ w in 𝓝 z, ‖w‖ ≤ 1 → g w = li2 w := by
  have hS : {w : ℂ | w ≠ 0 ∧ 0 < (1-w).re} ∈ 𝓝 z := by
    exact inter_mem (isOpen_ne.mem_nhds hn)
      ((isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (fun w : ℂ => (1-w).re) by fun_prop)).mem_nhds
        (right hz ho))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hS
  have hf : DifferentiableOn ℂ (fun w : ℂ => -log (1-w)/w) (Metric.ball z r) := by
    intro w hw
    obtain ⟨h₀,h₁⟩ := hball hw
    have hc := ((hasDerivAt_id' w).const_sub 1).clog (Or.inl h₁)
    exact (hc.neg.div (hasDerivAt_id' w) h₀).differentiableAt.differentiableWithinAt
  obtain ⟨g,hg,hg'⟩ := hf.isExactOn_ball.with_val_at z (li2 z)
  have hz' := Metric.mem_ball_self (x:=z) hr
  refine ⟨g,hg' _ hz',?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw hw'
  by_cases he : z=w
  · rwa [← he]
  let p : ℂ → ℂ := fun t => (1-t)*z+t*w
  have pt (t : ℝ) : p t = (1-t) • z + t • w := by
    simp [p,Complex.real_smul]
  have hmem {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : p t ∈ Metric.ball z r := by
    rw [pt]
    exact convex_ball z r hz' hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hle {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖p t‖ ≤ 1 := by
    rw [pt]
    have h := convex_closedBall (0:ℂ) 1
      (show z ∈ Metric.closedBall (0:ℂ) 1 by simpa using hz)
      (show w ∈ Metric.closedBall (0:ℂ) 1 by simpa using hw')
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa using h
  let G : ℂ → ℂ := fun t => g (p t) - li2 (p t)
  have hc : ContinuousOn (fun t : ℝ => G t) (Set.Icc 0 1) := by
    have hp : ContinuousOn (fun t : ℝ => p t) (Set.Icc 0 1) := by unfold p; fun_prop
    exact (ContinuousOn.comp (continuousOn_of_forall_continuousAt
      (fun _ h => (hg' _ h).continuousAt)) hp (fun _ ht => hmem ht)).sub
      (closed_cont.comp hp (fun _ ht => hle ht))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt G 0 (t:ℂ) := by
    have hlt : ‖p t‖ < 1 := by
      have h := strictConvex_closedBall ℝ (0:ℂ) 1
        (show z ∈ Metric.closedBall (0:ℂ) 1 by simpa using hz)
        (show w ∈ Metric.closedBall (0:ℂ) 1 by simpa using hw') he
        (sub_pos.mpr ht.2) ht.1 (by ring)
      rw [interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0)] at h
      rw [pt]
      simpa using h
    have hm := hmem (Set.Ioo_subset_Icc_self ht)
    have hp := (((hasDerivAt_id' (t:ℂ)).const_sub 1).mul_const z).add
      ((hasDerivAt_id' (t:ℂ)).mul_const w)
    have hd := ((hg' _ hm).sub (li2_deriv hlt (hball hm).1)).comp (t:ℂ) hp
    rw [sub_self,zero_mul] at hd
    exact hd
  have hh : G 1 = G 0 := by
    apply Complex.ext
    · simpa only [Function.comp_apply,Complex.ofReal_one,Complex.ofReal_zero] using
        endpoint (by norm_num : (0:ℝ)<1) (continuous_re.comp_continuousOn hc)
          (fun t ht => by simpa [Function.comp_def] using (hd t ht).real_of_complex)
    simpa only [Function.comp_apply,Complex.ofReal_one,Complex.ofReal_zero] using
      endpoint (by norm_num : (0:ℝ)<1) (continuous_im.comp_continuousOn hc)
        (fun t ht => by simpa [Function.comp_def] using imag_deriv (hd t ht))
  simpa [G,p,hg,sub_eq_zero] using hh
end BBP.Bloch
end
