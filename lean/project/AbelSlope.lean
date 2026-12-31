import AbelBranch

/-! Local lifts expressed by logarithmic velocity on the punctured plane. -/
noncomputable section
namespace BBP.Abel
open Complex Filter Topology

theorem branch_log {x : ℂ} {f v m : ℂ → ℂ} (hn : f x ≠ 0)
    (df : ∀ᶠ t in 𝓝 x, HasDerivAt f (f t*m t) t)
    (hv : ∀ᶠ t in 𝓝 x, exp (v t) = 1-f t ∧ DifferentiableAt ℂ v t) :
    ∃ g : ℂ → ℂ, ∀ᶠ t in 𝓝 x, q (g t) = q (liftF (f t) (v t)) ∧
      HasDerivAt g (-v t * m t) t := by
  have ho : 1-f x ≠ 0 := by rw [← hv.self_of_nhds.1];exact exp_ne_zero _
  have dv : ∀ᶠ t in 𝓝 x, exp (v t) = 1-f t ∧ HasDerivAt v (-(f t*m t)/(1-f t)) t := by
    filter_upwards [df,hv,hv.eventually_nhds] with t ht hs hs'
    refine ⟨hs.1,hs.2.hasDerivAt.congr_deriv ?_⟩
    have he := hs.2.hasDerivAt.cexp
    have hd := (ht.const_sub 1).congr_of_eventuallyEq
      (f₁:=fun y => exp (v y)) (hs'.mono (fun _ h => h.1))
    have h := he.unique hd
    rw [← hs.1,eq_div_iff (exp_ne_zero _),mul_comm]
    exact h
  obtain ⟨g,hg⟩ := branch (m:=fun t => f t*m t) (v:=v) hn ho df dv
  refine ⟨g,?_⟩
  filter_upwards [hg,df.self_of_nhds.continuousAt.eventually (isOpen_ne.eventually_mem hn)]
    with t ht h0
  refine ⟨ht.1,ht.2.congr_deriv ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ h0]

end BBP.Abel
end
