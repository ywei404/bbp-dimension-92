import CubicParallel

/-! # Angular deformation and its exact derivative -/
noncomputable section
namespace BBP.Angle
open Real
open BBP.Dimension (u)
set_option maxHeartbeats 1600000

def shifted (j : ℕ) (θ : ℝ) :=
  32*cos (j*(π/4+θ)) + (correction j:ℝ) +
    if 5 ∣ j then 200*cos ((j:ℝ)/5*(3*π/4+2*θ)) else 0

def summand (s j : ℕ) (θ : ℝ) := weight s j * shifted j θ / (j:ℝ)^2

def slopeCoeff (j : ℕ) (θ : ℝ) :=
  -32*sin (j*(π/4+θ)) - if 5 ∣ j then 80*sin ((j:ℝ)/5*(3*π/4+2*θ)) else 0

def derived (s j : ℕ) (θ : ℝ) := weight s j * slopeCoeff j θ / (j:ℝ)
def F (s : ℕ) (θ : ℝ) := ∑' j, summand s j θ

theorem der_shifted (j : ℕ) (θ : ℝ) :
    HasDerivAt (shifted j) (j*slopeCoeff j θ) θ := by
  have h₁ := ((((hasDerivAt_id' θ).const_add (π/4)).const_mul (j:ℝ)).cos.const_mul 32).add_const
    (correction j:ℝ)
  have h₂ := ((((hasDerivAt_id' θ).const_mul 2).const_add (3*π/4)).const_mul ((j:ℝ)/5)).cos.const_mul 200
  by_cases hd : 5 ∣ j
  · simp only [slopeCoeff,ite_eq_left hd]
    convert h₁.add h₂ using 1
    · funext y; simp only [shifted,ite_eq_left hd,Pi.add_apply]
    ring
  simp only [slopeCoeff,ite_eq_right hd,sub_zero]
  convert h₁ using 1
  · funext y; simp only [shifted,ite_eq_right hd,add_zero]
  ring

theorem der_summand (s j : ℕ) (θ : ℝ) :
    HasDerivAt (summand s j) (derived s j θ) θ := by
  convert (((der_shifted j θ).const_mul (weight s j)).div_const ((j:ℝ)^2)) using 1
  · rfl
  unfold derived
  by_cases hj : j = 0
  · simp [hj]
  field_simp

theorem derived_bound (s j : ℕ) (θ : ℝ) :
    ‖derived s j θ‖ ≤ u^s*112*t^j := by
  have h : |slopeCoeff j θ| ≤ 112 := by
    unfold slopeCoeff
    apply (abs_sub _ _).trans
    split <;> rw [abs_mul] <;> norm_num [abs_mul] <;>
      linarith [abs_sin_le_one (j*(π/4+θ)),abs_sin_le_one ((j:ℝ)/5*(3*π/4+2*θ))]
  simpa only [derived,pow_one] using bound s 1 j (by decide) _ _ h

theorem at_zero (j : ℕ) :
    shifted j 0 = d j ∧ slopeCoeff j 0 = -16/3*p j := by
  simp only [shifted,d,slopeCoeff,p,mul_zero,add_zero]
  by_cases hj : 5 ∣ j
  · simp only [ite_eq_left hj]
    obtain ⟨k,rfl⟩ := hj
    rw [show (↑(5*k:ℕ):ℝ)/5*(3*π/4)= -(↑(5*k:ℕ)*(π/4))+(k:ℝ)*(2*π) by push_cast; ring,
      sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,cos_neg,sin_neg]
    constructor <;> ring
  simp only [ite_eq_right hj]
  constructor <;> ring

theorem angular_derivative {s : ℕ} (hs : s=1 ∨ s=2) :
    F s 0 = 14/9*u^s*π^2 ∧ HasDerivAt (F s) (-16/3*u^s*π) 0 := by
  have hv : HasSum (fun j => summand s j 0) (14/9*u^s*π^2) := by
    simpa only [summand,fun j => (at_zero j).1] using value_sum hs
  have hd : HasSum (fun j => derived s j 0) (-16/3*u^s*π) := by
    rw [mul_assoc (-16/3:ℝ)]
    refine ((slope_sum hs).mul_left (-16/3:ℝ)).congr_fun ?_
    intro j
    rw [derived,(at_zero j).2]
    ring
  refine ⟨hv.tsum_eq,?_⟩
  rw [← hd.tsum_eq]
  exact hasDerivAt_tsum (g:=summand s) (g':=derived s) (y₀:=0)
    ((summable_geometric_of_lt_one t_pos.le lt_one).mul_left (u^s*112))
    (der_summand s) (derived_bound s) hv.summable (0:ℝ)

#print axioms angular_derivative
end BBP.Angle
end
