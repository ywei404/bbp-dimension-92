import AbelPeriod

/-! Invariance of the lifted five-term expression under branch changes. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations
set_option maxHeartbeats 1800000

def p (a b : ℂ) := a*(1-b)/(1-a*b)

lemma p_flip (a b : ℂ) : p b a = b*(1-a)/(1-a*b) := by rw [p,mul_comm b a]

lemma p_comp {a b : ℂ} (h : 1-a*b ≠ 0) :
    1-p a b = (1-a)/(1-a*b) := by unfold p;field_simp;ring

def P (a b c d h : ℂ) : ℂ :=
  liftF a c + liftF b d - liftF (a*b) h - liftF (p a b) (c-h) -
    liftF (p b a) (d-h) - (c-h)*(d-h)

def W (a b : ℂ) : Q := q (P a b (log (1-a)) (log (1-b)) (log (1-a*b)))

lemma W_flip (a b : ℂ) : W a b = W b a := by
  unfold W P
  rw [mul_comm b a]
  congr 1
  ring

lemma p_logs {a b c d h : ℂ} (ha : a ≠ 0)
    (hd : exp d = 1-b) (hh : exp h = 1-a*b) (_hc : exp c = 1-a) :
    Small (log (p a b) - log a - (d-h)) := by
  have e : exp (log a + (d-h)) = p a b := by
    rw [exp_add,exp_log ha,exp_sub,hd,hh,p,mul_div_assoc]
  simpa only [sub_add_eq_sub_sub] using small_log e

lemma W_adjust {a b c d h : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : exp c = 1-a) (hd : exp d = 1-b) (hh : exp h = 1-a*b) :
    q (P a b c d h) = W a b := by
  let u := log (1-a)-c
  let v := log (1-b)-d
  let w := log (1-a*b)-h
  let l := log (p a b) - log a - (d-h)
  let r := log (p b a) - log b - (c-h)
  let k := log (a*b) - (log a + log b)
  have su : Small u := small_log hc
  have sv : Small v := small_log hd
  have sw : Small w := small_log hh
  have sl : Small l := p_logs ha hd hh hc
  have sr : Small r := p_logs hb hc (by rwa [mul_comm b a]) hd
  have sk : Small k := small_log (by rw [exp_add,exp_log ha,exp_log hb])
  unfold W
  symm
  apply q_trans
  rw [show P a b (log (1-a)) (log (1-b)) (log (1-a*b)) - P a b c d h =
      (u-w)*l + (v-w)*r + w*k - (u-w)*(v-w) by
    unfold P liftF u v w l r k;ring]
  rw [map_sub,map_add,map_add,(su.sub sw).product sl,(sv.sub sw).product sr,
    sw.product sk,(su.sub sw).product (sv.sub sw),add_zero,add_zero,sub_zero]

end BBP.Abel
end
