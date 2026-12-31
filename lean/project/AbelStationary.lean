import AbelP
import AbelSlope

/-! Propagation of the ordinary Abel equation in a single variable. -/
noncomputable section
namespace BBP.Abel
open Complex Filter Topology

lemma p_der {x b : ℂ} (hx : x ≠ 0) (hh : 1-x*b ≠ 0) :
    HasDerivAt (fun t => p t b) (p x b * (1/x + b/(1-x*b))) x := by
  have di := hasDerivAt_id' x
  have dxb : HasDerivAt (fun y => y*b) b x := by simpa using di.mul_const b
  unfold p
  convert ((di.mul_const (1-b)).div (dxb.const_sub 1) hh) using 1
  generalize he : 1-x*b = d
  have hn : d ≠ 0 := he ▸ hh
  field_simp
  ring

lemma r_der {x b : ℂ} (hc : 1-x ≠ 0) (hh : 1-x*b ≠ 0) :
    HasDerivAt (p b) (p b x * (-1/(1-x) + b/(1-x*b))) x := by
  have di := hasDerivAt_id' x
  have dxb : HasDerivAt (fun y => y*b) b x := by simpa using di.mul_const b
  rw [p_flip]
  rw [show p b = (fun t => b*(1-t)/(1-t*b)) from funext fun _ => p_flip _ _]
  convert (((di.const_sub 1).const_mul b).div (dxb.const_sub 1) hh) using 1
  generalize he : 1-x*b = d
  have hn : d ≠ 0 := he ▸ hh
  field_simp
  ring

set_option maxHeartbeats 2500000 in
lemma W_local {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 1-a ≠ 0) (hd : 1-b ≠ 0) (hh : 1-a*b ≠ 0) :
    ∀ᶠ t in 𝓝 a, W a b = W t b := by
  have np : p a b ≠ 0 := div_ne_zero (mul_ne_zero ha hd) hh
  have nr : p b a ≠ 0 := by rw [p_flip];exact div_ne_zero (mul_ne_zero hb hc) hh
  have di : ∀ᶠ t in 𝓝 a, HasDerivAt (fun z : ℂ => z) 1 t :=
    Eventually.of_forall hasDerivAt_id'
  have db : ∀ᶠ t in 𝓝 a, HasDerivAt (fun z : ℂ => z*b) b t :=
    Eventually.of_forall (fun t => by simpa using (hasDerivAt_id' t).mul_const b)
  have nd := di.self_of_nhds.continuousAt.eventually (isOpen_ne.eventually_mem ha)
  have nc := (di.self_of_nhds.continuousAt.const_sub 1).eventually (isOpen_ne.eventually_mem hc)
  have nh := (db.self_of_nhds.continuousAt.const_sub 1).eventually (isOpen_ne.eventually_mem hh)
  obtain ⟨c,hc'⟩ := local_log (f':=fun _ => -1) (di.mono fun _ ht => ht.const_sub 1) hc
  obtain ⟨h,hh'⟩ := local_log (f':=fun _ => -b) (db.mono fun _ ht => ht.const_sub 1) hh
  let d := log (1-b)
  have de : exp d = 1-b := exp_log hd
  obtain ⟨j,hj⟩ := branch (m:=fun _ => 1) ha hc di hc'
  obtain ⟨k,hk⟩ := branch (m:=fun _ => b) (x:=a) (f:=fun t => t*b) (mul_ne_zero ha hb) hh db hh'
  obtain ⟨l,hl⟩ := branch_log (x:=a) (f:=fun t => p t b) (v:=fun t => c t - h t)
    (m:=fun t => 1/t + b/(1-t*b)) np
    (by filter_upwards [nd,nh] with t h₁ h₂;exact p_der h₁ h₂)
    (by
      filter_upwards [hc',hh',nh] with t ht hu hv
      refine ⟨?_,(ht.2.sub hu.2).differentiableAt⟩
      rw [exp_sub,ht.1,hu.1,p_comp hv])
  obtain ⟨r,hr⟩ := branch_log (x:=a) (f:=p b) (v:=fun t => d - h t)
    (m:=fun t => -1/(1-t) + b/(1-t*b)) nr
    (by filter_upwards [nc,nh] with t h₁ h₂;exact r_der h₁ h₂)
    (by
      filter_upwards [hh',nh] with t hu hv
      refine ⟨?_,(hu.2.const_sub d).differentiableAt⟩
      have hv' : 1-b*t ≠ 0 := by rw [mul_comm b t];exact hv
      rw [exp_sub,de,hu.1,p_comp hv',mul_comm b t])
  apply local_constant (H:=fun t => W t b)
    (fun t => j t + liftF b d - k t - l t - r t - (c t-h t)*(d-h t))
  filter_upwards [hc',hh',hj,hk,hl,hr,nd] with t hC hH hj' hk' hl' hr' ht
  constructor
  · rw [← W_adjust ht hb hC.1 de hH.1,P]
    simp only [map_add,map_sub,hj'.1,hk'.1,hl'.1,hr'.1]
  have tt : t ≠ 0 := ht
  have mv := (((((hj'.2.add_const (liftF b d)).sub hk'.2).sub hl'.2).sub hr'.2).sub
    ((hC.2.sub hH.2).mul (hH.2.const_sub d)))
  apply mv.congr_deriv
  rw [show -h t/(t*b)*b = -h t/t by field_simp]
  simp only [Pi.sub_apply]
  ring

end BBP.Abel
end
