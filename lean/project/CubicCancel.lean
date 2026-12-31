import CubicBloch

/-! # A five-term identity including boundary arguments -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex Filter Topology
set_option maxHeartbeats 450000

theorem R_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : R (x*y) = R x + R y := by
  rw [R,R,R,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]

theorem R_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : R (x/y) = R x - R y := by
  rw [R,R,R,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]

def B (a x : ℂ) := (1-a*x)/(1-x)
def C (a x : ℂ) := a/B a x

theorem cancel {a x v : ℂ}
    (ha : a ≠ 0) (ho : a ≠ 1) (hx : x ≠ 0) (h₁ : 1-x ≠ 0) (h₂ : 1-a*x ≠ 0) :
    differential x v - differential (a*x) (a*v) -
      differential (B a x) ((-(a*v)*(1-x)-(1-a*x)*(-v))/(1-x)^2) -
      differential (C a x) ((0*B a x - a*((-(a*v)*(1-x)-(1-a*x)*(-v))/(1-x)^2))/(B a x)^2)
      = 0 := by
  have hb : B a x ≠ 0 := div_ne_zero h₂ h₁
  let u := -v/(1-x)
  let w := -(a*v)/(1-a*x)
  let r := (-(a*v)*(1-x)-(1-a*x)*(-v))/(1-x)^2
  have e₁ : 1-B a x = ((a-1)*x)/(1-x) := by unfold B; field_simp; ring
  have e₂ : 1-C a x = (1-a)/(1-a*x) := by unfold C B; field_simp; ring
  have hp : R (1-B a x) = R (1-C a x) + R x + R (B a x) := by
    rw [e₁,e₂,R_div (mul_ne_zero (sub_ne_zero.mpr ho) hx) h₁,
      R_mul (sub_ne_zero.mpr ho) hx,R_div (sub_ne_zero.mpr ho.symm) h₂,B,R_div h₂ h₁,
      show R (a-1) = R (1-a) by rw [R,R,norm_sub_rev]]
    ring
  have h' : (a*v)/(a*x)=v/x := by field_simp
  have h₃ : r/(B a x) = w-u := by unfold r B w u; field_simp
  have h₄ : -r/(1-B a x) = v/x-u := by
    rw [e₁]
    have h := sub_ne_zero.mpr ho
    unfold r u; field_simp; ring
  let s := (0*B a x - a*r)/(B a x)^2
  have h₅ : s/(C a x) = -(w-u) := by
    rw [← h₃,C]
    unfold s
    field_simp
    ring
  have h₆ : -s/(1-C a x) = -w := by
    rw [e₂]
    have h := sub_ne_zero.mpr ho.symm
    unfold s B r w
    field_simp
    ring
  unfold differential
  rw [h',h₃,h₄,h₅,h₆,hp,R_mul ha hx,C,R_div ha hb]
  simp only [sub_im,neg_im]
  unfold u w
  rw [show R (B a x) = R (1-a*x)-R (1-x) by rw [B,R_div h₂ h₁]]
  ring


#print axioms cancel
end BBP.Bloch
end
