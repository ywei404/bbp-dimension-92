import AbelPeriod

/-! Local logarithms and the constancy principle on a finitely punctured plane. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations Filter Topology

theorem local_log {f f' : ℂ → ℂ} {x : ℂ}
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hn : f x ≠ 0) :
    ∃ u : ℂ → ℂ, ∀ᶠ t in 𝓝 x, exp (u t) = f t ∧ HasDerivAt u (f' t/f t) t := by
  refine ⟨fun t => log (f x) + log (f t/f x),?_⟩
  have hsl : ∀ᶠ t in 𝓝 x, f t / f x ∈ slitPlane :=
    (hd.self_of_nhds.continuousAt.div_const _).eventually
      (isOpen_slitPlane.eventually_mem (by simp [div_self hn,one_mem_slitPlane]))
  filter_upwards [hd,hsl] with t ht hs
  have h0 := slitPlane_ne_zero hs
  have ht0 : f t ≠ 0 := by intro e; rw [e,zero_div] at h0; contradiction
  constructor
  · rw [exp_add,exp_log hn,exp_log h0,mul_div_cancel₀ _ hn]
  apply (((ht.div_const _).clog hs).const_add _).congr_deriv
  field_simp

theorem local_constant {H : ℂ → Q} {x : ℂ} (f : ℂ → ℂ)
    (hd : ∀ᶠ t in 𝓝 x, q (f t) = H t ∧ HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 x, H x = H t := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hd
  have hm := Metric.mem_ball_self (x:=x) hr
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  have ha : DifferentiableOn ℂ f (Metric.ball x r) :=
    fun y hy => (hb hy).2.differentiableAt.differentiableWithinAt
  have hz : ∀ y ∈ Metric.ball x r, fderivWithin ℂ f (Metric.ball x r) y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hb hy).2.hasFDerivAt.fderiv]
    ext
    simp
  rw [← (hb hm).1,← (hb ht).1, (convex_ball x r).is_const_of_fderivWithin_eq_zero ha hz hm ht]

theorem global_constant {S : Set ℂ} (hs : S.Finite) (H : ℂ → Q)
    (h : ∀ x ∈ Sᶜ, ∀ᶠ t in 𝓝 x, H x = H t) {x y : ℂ} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) :
    H x = H y := by
  have hp : IsPathConnected Sᶜ := hs.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [rank_real_complex]; norm_num)
  exact hp.isConnected.isPreconnected.induction₂ (fun a b => H a = H b)
    (fun a ha => (h a ha).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ hu hv => hu.trans hv)
    (fun _ _ _ _ hu => hu.symm) hx hy

end BBP.Abel
end
