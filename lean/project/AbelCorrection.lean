import AbelP

/-! From the lifted Abel expression to the corrected classes. -/
noncomputable section
namespace BBP.Abel
open Complex

lemma R_change (L : Logs) {z v : ℂ} (hz : L.G z) (hv : exp v = 1-z) :
    R L z = q (liftF z v + L.s z*v - L.s z * L.s (1-z)/2) := by
  symm
  apply q_trans
  unfold liftF
  convert (show Small (log z-L.s z) from L.lifting hz).product (small_log hv) using 2
  ring

lemma p_image (L : Logs) {a b : ℂ} (ha : L.G a) (hc : L.G (1-a))
    (hd : L.G (1-b)) (hh : L.G (1-a*b)) :
    L.G (p a b) ∧ L.s (p a b) = L.s a + L.s (1-b) - L.s (1-a*b) ∧
    L.s (1-p a b) = L.s (1-a)-L.s (1-a*b) := by
  refine ⟨L.div (L.mul ha hd) hh,?_,?_⟩
  · rw [p,L.sub (L.mul ha hd) hh,L.add ha hd]
  rw [p_comp (L.ne hh),L.sub hc hh]

set_option maxHeartbeats 2300000 in
theorem corrected (L : Logs) {a b : ℂ} (ha : L.G a) (hb : L.G b)
    (hc : L.G (1-a)) (hd : L.G (1-b)) (hh : L.G (1-a*b)) :
    R L a + R L b - R L (a*b) - R L (p a b) - R L (p b a) = W a b := by
  let c := log (1-a)
  let d := log (1-b)
  let h := log (1-a*b)
  have ec : exp c = 1-a := exp_log (L.ne hc)
  have ed : exp d = 1-b := exp_log (L.ne hd)
  have eh : exp h = 1-a*b := exp_log (L.ne hh)
  have hh' : L.G (1-b*a) := by rwa [mul_comm b a]
  obtain ⟨hp,hp',hp''⟩ := p_image L ha hc hd hh
  obtain ⟨hr,hr',hr''⟩ := p_image L hb hd hc hh'
  rw [mul_comm b a] at hr' hr''
  have ep : exp (c-h) = 1-p a b := by rw [exp_sub,ec,eh,p_comp (L.ne hh)]
  have er : exp (d-h) = 1-p b a := by rw [exp_sub,ed,eh,p_comp (L.ne hh'),mul_comm b a]
  have sc : Small (c-L.s (1-a)) := L.lifting hc
  have sd : Small (d-L.s (1-b)) := L.lifting hd
  have sh : Small (h-L.s (1-a*b)) := L.lifting hh
  rw [R_change L ha ec,R_change L hb ed,R_change L (L.mul ha hb) eh,
    R_change L hp ep,R_change L hr er,hp',hp'',hr',hr'',L.add ha hb,
    ← map_add,← map_sub,← map_sub,← map_sub,← W_adjust (L.ne ha) (L.ne hb) ec ed eh]
  apply q_trans
  unfold P
  convert (sc.sub sh).product (sd.sub sh) using 2
  ring

end BBP.Abel
end
