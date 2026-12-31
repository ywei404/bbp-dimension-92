import CubicRoots
import CubicCancel
import CubicOddRows

/-! # The special arguments of the logarithmic rows -/
noncomputable section
namespace BBP.Bloch
open Complex BBP.LogGrid
open BBP.SmallKernel (val)
open scoped ComplexConjugate
set_option maxHeartbeats 680000

def FiveLaw : Prop := ∀ {a z : ℂ} (_ha : a ≠ 0) (_ho : a ≠ 1) (_hz : z ≠ 0) (_hz' : ‖z‖ < 1)
    (_ha' : ‖a‖ ≤ 1)
    (_hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖B a (t*z)‖ ≤ 1 ∧ ‖C a (t*z)‖ ≤ 1),
    D z - D (a*z) + D a - D (B a z) - D (C a z) = 0

theorem angles (five : FiveLaw) {a b c z : ℂ} (hz : ‖z‖ < 1) (hn : z ≠ 0) (ha : ‖a‖ = 1) (ho : a ≠ 1)
    (he : a*z = conj z) (hf : b*(1-z) = 1-conj z) (hg : c*b = a) :
    2*D z = -D a + D b + D c := by
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖B a (t*z)‖ = 1 := by
    have h : 1-t*z ≠ (0:ℂ) := by
      have hl : ‖(t:ℂ)*z‖ < 1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
      intro hh
      rw [← sub_eq_zero.mp hh,norm_one] at hl
      exact lt_irrefl _ hl
    rw [B,mul_left_comm a (t:ℂ),he,show 1-(t:ℂ)*conj z = conj (1-t*z) by simp,
      norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr h)]
  have hi : 1-z ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hz
    exact lt_irrefl _ hz
  have hb : B a z = b := by rw [B,he,div_eq_iff hi,hf]
  have hb' : b ≠ 0 := by
    have h := hnorm 1 ⟨by norm_num,le_rfl⟩
    rw [ofReal_one,one_mul,hb] at h
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hc : C a z = c := by rw [C,hb,div_eq_iff hb',hg]
  have h := five (z:=z) (a:=a) (norm_ne_zero_iff.mp (by rw [ha]; norm_num)) ho hn hz ha.le
    (fun t ht => ⟨(hnorm t ht).le,by rw [C,norm_div,ha,hnorm t ht]; norm_num⟩)
  rw [he,hb,hc,D_conj hz.le] at h
  linarith

private theorem interior {z : ℂ} (h : z.re*z.re+z.im*z.im < 1) :
    ‖z‖ < 1 := by
  have he := Complex.sq_norm z
  rw [normSq_apply] at he
  nlinarith

private theorem minus_one : D (-1) = 0 := by simpa using D_real (-1) (by norm_num)
private theorem conj_I_val : D (conj I) = -G := D_conj norm_I.le
private theorem conj_lam : D (conj lam) = -H := D_conj lam_norm.le
private theorem conj_mu : D (conj μ) = -(2/3)*H := by rw [D_conj μ_norm.le,μ_eq]; ring

theorem val_Z (five : FiveLaw) : D (val BBP.SmallKernel.Z) = G := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val BBP.SmallKernel.Z‖ < 1 := by
    apply interior
    norm_num [val,BBP.SmallKernel.Z]
  have hn : val BBP.SmallKernel.Z ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,BBP.SmallKernel.Z] at h
  have ho : (conj I:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h

  have h := angles five (z:=val BBP.SmallKernel.Z) (a:=conj I) (b:=I) (c:=-1) h₀ hn (by simp) ho
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.Z,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.Z,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.Z,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
  rw [conj_I_val,minus_one] at h
  simp only [G] at *
  linarith

theorem val_X (five : FiveLaw) : D (val BBP.SmallKernel.X) = -5/6*H := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val BBP.SmallKernel.X‖ < 1 := by
    apply interior
    norm_num [val,BBP.SmallKernel.X]
    nlinarith [sqrt3]
  have hn : val BBP.SmallKernel.X ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,BBP.SmallKernel.X] at h
  have ho : (μ:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h

  have h := angles five (z:=val BBP.SmallKernel.X) (a:=μ) (b:=conj lam) (c:=-1) h₀ hn (μ_norm) ho
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.X,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.X,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.X,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
  rw [μ_eq,conj_lam,minus_one] at h
  simp only [H] at *
  linarith

theorem val_P (five : FiveLaw) : D (val BBP.SmallKernel.P) = (-D κ-H+G)/2 := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val BBP.SmallKernel.P‖ < 1 := by
    apply interior
    norm_num [val,BBP.SmallKernel.P]
    nlinarith [sqrt3]
  have hn : val BBP.SmallKernel.P ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,BBP.SmallKernel.P] at h; linarith
  have ho : (κ:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h
    nlinarith [sqrt3]
  have h := angles five (z:=val BBP.SmallKernel.P) (a:=κ) (b:=conj lam) (c:=I) h₀ hn (κ_norm) ho
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.P,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.P,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.P,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
  rw [conj_lam] at h
  simp only [G,H] at *
  linarith

theorem val_R (five : FiveLaw) : D (val BBP.SmallKernel.R) = (-D ν+H+G)/2 := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val BBP.SmallKernel.R‖ < 1 := by
    apply interior
    norm_num [val,BBP.SmallKernel.R]
    nlinarith [sqrt3]
  have hn : val BBP.SmallKernel.R ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,BBP.SmallKernel.R] at h; linarith
  have ho : (ν:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h
    linarith
  have h := angles five (z:=val BBP.SmallKernel.R) (a:=ν) (b:=lam) (c:=I) h₀ hn (ν_norm) ho
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.R,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.R,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,BBP.SmallKernel.R,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im]; nlinarith [sqrt3])

  simp only [G,H] at *
  linarith

theorem val_y1 (five : FiveLaw) : D (val y1) = -5/6*H := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val y1‖ < 1 := by
    apply interior
    norm_num [val,y1]
    nlinarith [sqrt3]
  have hn : val y1 ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,y1] at h
  have ho : (-1:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h

  have h := angles five (z:=val y1) (a:=-1) (b:=conj lam) (c:=conj μ) h₀ hn (by simp) ho
    (by apply Complex.ext <;> norm_num [val,y1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
    (by apply Complex.ext <;> norm_num [val,y1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,y1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
  rw [minus_one,conj_lam,conj_mu] at h
  simp only [H] at *
  linarith

theorem val_y2 (five : FiveLaw) : D (val y2) = -2/3*H := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val y2‖ < 1 := by
    apply interior
    norm_num [val,y2]
    nlinarith [sqrt3]
  have hn : val y2 ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,y2] at h
  have ho : (lam:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h

  have h := angles five (z:=val y2) (a:=lam) (b:=conj lam) (c:=μ) h₀ hn (lam_norm) ho
    (by apply Complex.ext <;> norm_num [val,y2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,y2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,y2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
  rw [conj_lam,μ_eq] at h
  simp only [H] at *
  linarith

theorem val_q1 (five : FiveLaw) : D (val q1) = (-D κ-G+2/3*H)/2 := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val q1‖ < 1 := by
    apply interior
    norm_num [val,q1]
    nlinarith [sqrt3]
  have hn : val q1 ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,q1] at h; nlinarith [sqrt3]
  have ho : (κ:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h
    nlinarith [sqrt3]
  have h := angles five (z:=val q1) (a:=κ) (b:=conj I) (c:=μ) h₀ hn (κ_norm) ho
    (by apply Complex.ext <;> norm_num [val,q1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,q1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,q1,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im])
  rw [conj_I_val,μ_eq] at h
  simp only [G,H] at *
  linarith

theorem val_q2 (five : FiveLaw) : D (val q2) = (-D ν-G-2/3*H)/2 := by
  have hs : 1 < Real.sqrt 3 := by nlinarith [sqrt3,Real.sqrt_nonneg 3]
  have h₀ : ‖val q2‖ < 1 := by
    apply interior
    norm_num [val,q2]
    nlinarith [sqrt3]
  have hn : val q2 ≠ 0 := by
    intro hh
    have h := congrArg Complex.im hh
    norm_num [val,q2] at h; linarith
  have ho : (ν:ℂ) ≠ 1 := by
    intro hh
    have h := congrArg Complex.re hh
    norm_num [κ,ν,μ,lam] at h
    linarith
  have h := angles five (z:=val q2) (a:=ν) (b:=conj I) (c:=conj μ) h₀ hn (ν_norm) ho
    (by apply Complex.ext <;> norm_num [val,q2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,q2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im] <;> nlinarith [sqrt3])
    (by apply Complex.ext <;> norm_num [val,q2,κ,ν,μ,lam,Complex.mul_re,Complex.mul_im]; nlinarith [sqrt3])
  rw [conj_I_val,conj_mu] at h
  simp only [G,H] at *
  linarith

#print axioms val_Z
#print axioms val_X
#print axioms val_q1
end BBP.Bloch
end
