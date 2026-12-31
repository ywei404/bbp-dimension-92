import AbelBranch

/-! Reflection and inversion in the additive period quotient. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations Filter Topology
open scoped Real
set_option maxHeartbeats 1000000

theorem inv (L : Logs) {a : ℂ} (ha : L.G a) (hc : L.G (1-a)) :
    R L (1/a) = -R L a := by
  have hn := L.ne ha
  have e : 1-1/a = (1-a)/(-a) := by field_simp; ring
  have hneg : L.G (-a) := by simpa using L.mul L.neg_one ha
  have hlog : L.s (1-1/a) = L.s (1-a)-L.s a := by rw [e,L.sub hc hneg,L.sign ha]
  have hs : Small (log (1-a)-log (1-1/a)-L.s a) := by
    have h := (small_log (exp_ratio hn (L.ne hc))).neg.add (show Small (log (-a)-L.s (-a)) from L.lifting hneg)
    rw [neg_sub, L.sign ha,sub_add_sub_cancel] at h
    exact h
  apply eq_neg_of_add_eq_zero_left
  rw [R,R, ← map_add,L.sub L.one ha,L.unit,hlog]
  rw [show F (1/a) + (0-L.s a)*log (1-1/a) - (0-L.s a)*(L.s (1-a)-L.s a)/2 +
      (F a + L.s a*log (1-a)-L.s a*L.s (1-a)/2) =
      -((π:ℂ)^2/6)-(log (1-a)-log (1-1/a)-L.s a)^2/2 by
    linear_combination inversion hn (L.ne hc)]
  rw [map_sub,map_neg,q_pi,hs.square,neg_zero,sub_zero]

def E (a : ℂ) : Q := q (F a + F (1-a) + log a * log (1-a))

lemma E_adjust {a u v : ℂ} (hu : exp u = a) (hv : exp v = 1-a) :
    q (liftF a v + liftF (1-a) u + u*v) = E a := by
  unfold E
  apply q_trans
  rw [liftF,liftF,sub_sub_cancel]
  convert (small_log hu).product (small_log hv) using 2
  ring

lemma E_local {a : ℂ} (ha : a ≠ 0) (hc : 1-a ≠ 0) :
    ∀ᶠ t in 𝓝 a, E a = E t := by
  have di : ∀ᶠ t in 𝓝 a, HasDerivAt (fun z : ℂ => z) 1 t :=
    Eventually.of_forall hasDerivAt_id'
  have dc := di.mono fun t ht => ht.const_sub 1
  obtain ⟨u,hu⟩ := local_log (f':=fun _ => 1) di ha
  obtain ⟨v,hv⟩ := local_log (f':=fun _ => -1) dc hc
  obtain ⟨g,hg⟩ := branch (m:=fun _ => 1) ha hc di hv
  obtain ⟨k,hk⟩ := branch (f:=fun t => 1-t) (m:=fun _ => -1) (v:=u)
    hc (by simpa using ha) dc (by simpa using hu)
  apply local_constant (fun t => g t+k t+u t*v t)
  filter_upwards [hu,hv,hg,hk] with t h1 h2 h3 h4
  constructor
  · rw [map_add,map_add,h3.1,h4.1,← map_add,← map_add]
    exact E_adjust h1.1 h2.1
  apply ((h3.2.add h4.2).add (h1.2.mul h2.2)).congr_deriv
  ring

lemma half_value : E (1/2) = 0 := by
  have hr := EulerHalf pairedHalf
  have hi : (li2 (1/2)).im = 0 := by
    have hh := congrArg Complex.im (li2_conj (z:=1/2) (by norm_num))
    simp only [map_div₀,map_one,map_ofNat,conj_im] at hh
    linarith
  have hlog : log (1/2) = -(Real.log 2:ℂ) := by
    rw [← ofReal_ofNat, ← ofReal_one, ← ofReal_div, ← ofReal_log (by norm_num),
      Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub,ofReal_neg]
  have hLi : li2 (1/2) = ↑(π^2/12-(Real.log 2)^2/2:ℝ) := by
    exact Complex.ext (by rw [ofReal_re,hr]) (by rw [ofReal_im,hi])
  rw [E,show (1:ℂ)-1/2=1/2 by norm_num,F_inner (by norm_num),hlog,hLi]
  convert q_pi using 2
  push_cast
  ring

lemma reflection {a : ℂ} (ha : a ≠ 0) (hc : 1-a ≠ 0) : E a = 0 := by
  have he : E a = E (1/2) := by
    apply global_constant (S:={(0:ℂ),1}) (by simp)
    · intro x hx
      simp at hx
      exact E_local hx.1 (sub_ne_zero.mpr (Ne.symm hx.2))
    · simp [ha,(sub_ne_zero.mp hc).symm]
    norm_num
  rw [he,half_value]

theorem reflect (L : Logs) {a : ℂ} (ha : L.G a) (hc : L.G (1-a)) :
    R L (1-a) = -R L a := by
  apply eq_neg_of_add_eq_zero_left
  rw [R,R, ← map_add,sub_sub_cancel]
  have hs := (show Small (log a-L.s a) from L.lifting ha).product
    (show Small (log (1-a)-L.s (1-a)) from L.lifting hc)
  have he := reflection (L.ne ha) (L.ne hc)
  unfold E at he
  convert (show q (F a + F (1-a) + log a * log (1-a) -
    (log a-L.s a)*(log (1-a)-L.s (1-a))) = 0 by rw [map_sub,he,hs,sub_zero]) using 2
  ring

#print axioms inv
#print axioms reflect
end BBP.Abel
end
