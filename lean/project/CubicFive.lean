import CubicCancel
import CubicRoots
/-! # A five-term identity including boundary arguments -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex Filter Topology
set_option maxHeartbeats 420000

private theorem unity : D 1 = 0 := by simpa using D_real 1 (by norm_num)

theorem five {a z : ℂ} (ha : a ≠ 0) (ho : a ≠ 1) (hz : z ≠ 0) (hz' : ‖z‖ < 1)
    (ha' : ‖a‖ ≤ 1)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖B a (t*z)‖ ≤ 1 ∧ ‖C a (t*z)‖ ≤ 1) :
    D z - D (a*z) + D a - D (B a z) - D (C a z) = 0 := by
  let x : ℂ → ℂ := fun t => t*z
  let y : ℂ → ℂ := fun t => a*x t
  let b : ℂ → ℂ := fun t => B a (x t)
  let c : ℂ → ℂ := fun t => C a (x t)
  let F : ℝ → ℝ := fun t => D (x t) - D (y t) - D (b t) - D (c t)
  have small (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖x t‖ < 1 ∧ ‖y t‖ < 1 := by
    have h : ‖x t‖ < 1 := by
      unfold x
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz'
    exact ⟨h,by unfold y; rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha') h⟩
  have nz {u : ℂ} (hu : ‖u‖ < 1) : 1-u ≠ 0 := by
    intro e
    have h := sub_eq_zero.mp e
    rw [← h,norm_one] at hu
    exact lt_irrefl _ hu
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : b t ≠ 0 := by
    exact div_ne_zero (nz (small t ht).2) (nz (small t ht).1)
  have hc : ContinuousOn F (Set.Icc 0 1) := by
    have hx : ContinuousOn (fun t : ℝ => x t) (Set.Icc 0 1) := by unfold x; fun_prop
    have hy : ContinuousOn (fun t : ℝ => y t) (Set.Icc 0 1) := (continuousOn_const (c:=a)).mul hx
    have hb' : ContinuousOn (fun t : ℝ => b t) (Set.Icc 0 1) :=
      ((continuousOn_const (c:=(1:ℂ))).sub hy).div ((continuousOn_const (c:=(1:ℂ))).sub hx) (fun t ht => nz (small t ht).1)
    have hc' : ContinuousOn (fun t : ℝ => c t) (Set.Icc 0 1) := (continuousOn_const (c:=a)).div hb' hn
    unfold F
    exact (((D_cont.comp hx (fun t ht => (small t ht).1.le)).sub
      (D_cont.comp hy (fun t ht => (small t ht).2.le))).sub
      (D_cont.comp hb' (fun t ht => (hb t ht).1))).sub (D_cont.comp hc' (fun t ht => (hb t ht).2))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt F 0 t := by
    have ht' := Set.Ioo_subset_Icc_self ht
    have evt : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Set.Icc (0:ℝ) 1 := Icc_mem_nhds ht.1 ht.2
    have hx : HasDerivAt x z (t:ℂ) := by
      simpa [x] using (hasDerivAt_id' (t:ℂ)).mul_const z
    have hy : HasDerivAt y (a*z) (t:ℂ) := hx.const_mul a
    have hu := nz (small t ht').1
    have hv := nz (small t ht').2
    have nx : x t ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.1.ne') hz
    have hx' := derive_D hx (evt.mono (fun s hs => (small s hs).1.le)) nx
      (Ne.symm (sub_ne_zero.mp hu))
    have hy' := derive_D hy (evt.mono (fun s hs => (small s hs).2.le)) (mul_ne_zero ha nx)
      (Ne.symm (sub_ne_zero.mp hv))
    have hb₁ : b t ≠ 1 := by
      intro he
      have h := (div_eq_iff hu).mp he
      apply ho
      apply mul_right_cancel₀ nx
      linear_combination -h
    have hc₁ : c t ≠ 1 := by
      intro he
      have h := (div_eq_iff (hn t ht')).mp he
      rw [one_mul] at h
      have h' := (eq_div_iff hu).mp h
      apply ho
      linear_combination h'
    let r := (-(a*z)*(1-x t)-(1-a*x t)*(-z))/(1-x t)^2
    have db : HasDerivAt b r (t:ℂ) := (hy.const_sub 1).div (hx.const_sub 1) hu
    let s := (0*b t-a*r)/(b t)^2
    have dc : HasDerivAt c s (t:ℂ) := (hasDerivAt_const (t:ℂ) a).div db (hn t ht')
    have hb' := derive_D db (evt.mono (fun s hs => (hb s hs).1)) (hn t ht') hb₁
    have hc' := derive_D dc (evt.mono (fun s hs => (hb s hs).2)) (div_ne_zero ha (hn t ht')) hc₁
    have dd := ((hx'.sub hy').sub hb').sub hc'
    have he : differential (x t) z - differential (y t) (a*z) - differential (b t) r - differential (c t) s = 0 :=
      cancel (v:=z) ha ho nx hu hv
    rw [he] at dd
    exact dd
  have H := endpoint (by norm_num : (0:ℝ)<1) hc hd
  simp [F,x,y,b,c,C,B,unity,D_zero] at H
  unfold C B
  linarith
#print axioms five
end BBP.Bloch
end
