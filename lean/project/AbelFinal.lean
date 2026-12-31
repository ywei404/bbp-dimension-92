import AbelEuler
import AbelStationary
import AbelCorrection

/-! The corrected five-term law for arbitrary nondegenerate complex pairs.
We continue the identity by locally stationary lifts on the complement of
three points in each variable, exchanging variables between the two paths. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations

lemma W_constant {a b t : ℂ} (hb : b ≠ 0) (hd : 1-b ≠ 0) (ha : a ≠ 0)
    (hc : 1-a ≠ 0) (hh : 1-a*b ≠ 0) (ht : t ≠ 0) (hu : 1-t ≠ 0) (hv : 1-t*b ≠ 0) :
    W a b = W t b := by
  let S : Set ℂ := {0,1,1/b}
  have mem (z : ℂ) : z ∈ Sᶜ ↔ z ≠ 0 ∧ 1-z ≠ 0 ∧ 1-z*b ≠ 0 := by
    simp only [S,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,
      not_or,ne_eq,eq_div_iff hb,sub_eq_zero]
    grind
  apply global_constant (S:=S) (by simp [S]) (fun x => W x b)
  · intro x hx
    obtain ⟨hn,h₁,h₂⟩ := (mem x).mp hx
    exact W_local hn hb h₁ hd h₂
  · exact (mem a).mpr ⟨ha,hc,hh⟩
  exact (mem t).mpr ⟨ht,hu,hv⟩

lemma W_normal {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hp : ‖p a b‖ < 1) (hr : ‖p b a‖ < 1) : W a b = 0 := by
  have hm : ‖a*b‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb.le) ha
  have hn : 1-a*b ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hm
    exact lt_irrefl _ hm
  have hn' : 1-b*a ≠ 0 := by rwa [mul_comm b a]
  have h1 : log (1-p a b) = log (1-a)-log (1-a*b) := by
    rw [p_comp hn,BBP.Evaluations.Abel.logRatio ha hm]
  have h2 : log (1-p b a) = log (1-b)-log (1-a*b) := by
    rw [p_comp hn',mul_comm b a,BBP.Evaluations.Abel.logRatio hb hm]
  have h3 := abelDisc a b ha hb hp (by rw [← p_flip];exact hr)
  rw [← p_flip,BBP.Evaluations.Abel.logRatio ha hm,BBP.Evaluations.Abel.logRatio hb hm] at h3
  change li2 a + li2 b - li2 (a*b) - li2 (p a b) - li2 (p b a) = _ at h3
  unfold W P liftF
  rw [F_inner ha.le,F_inner hb.le,F_inner hm.le,F_inner hp.le,F_inner hr.le,h1,h2]
  simp only [sub_self,mul_zero,add_zero,h3,map_zero]

lemma W_half {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 1-a ≠ 0) (hd : 1-b ≠ 0) (hh : 1-a*b ≠ 0)
    (h2 : 1-1/2*b ≠ 0) : W a b = 0 := by
  rw [W_constant hb hd ha hc hh (t:=1/2) (by norm_num) (by norm_num) h2,W_flip]
  rw [mul_comm (1/2:ℂ) b] at h2
  rw [W_constant (t:=1/2) (by norm_num : (1/2:ℂ) ≠ 0) (by norm_num) hb hd h2
    (by norm_num) (by norm_num) (by norm_num)]
  apply W_normal <;> norm_num [p]

theorem W_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 1-a ≠ 0) (hd : 1-b ≠ 0) (hh : 1-a*b ≠ 0) : W a b = 0 := by
  by_cases h2 : 1-1/2*b ≠ 0
  · exact W_half ha hb hc hd hh h2
  have e : b = 2 := by
    have h := not_ne_iff.mp h2
    linear_combination -2*h
  subst b
  rw [W_constant hb hd ha hc hh (t:=1/3) (by norm_num) (by norm_num) (by norm_num),W_flip]
  apply W_half <;> norm_num

theorem pent (L : Logs) {a b : ℂ} (ha : L.G a) (hb : L.G b)
    (hc : L.G (1-a)) (hd : L.G (1-b)) (hh : L.G (1-a*b)) :
    R L a + R L b - R L (a*b) - R L (a*(1-b)/(1-a*b)) - R L (b*(1-a)/(1-a*b)) = 0 := by
  rw [← p_flip]
  exact (corrected L ha hb hc hd hh).trans
    (W_zero (L.ne ha) (L.ne hb) (L.ne hc) (L.ne hd) (L.ne hh))

#print axioms W_zero
#print axioms pent
end BBP.Abel
end
