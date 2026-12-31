import BBP1415

/-! # The five orbital linear relations with explicit coefficients

These are the logarithmic identities used by the local rank tests.
The statements below expose the individual linear combinations,
before passing to an inequality of dimensions.
-/
noncomputable section
namespace BBP.Zero.Images
open Polynomial Finset Module
open Complex (I log)
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

theorem exposed2 :
    ((-2:ℂ) * atom 2 4 0) + ((2:ℂ) * atom 2 6 0) + ((2:ℂ) * atom 2 6 1) + ((2:ℂ) * atom 2 12 0) + (atom 2 12 2) + ((-1:ℂ) * atom 2 12 3) + (atom 2 16 2) = 0 ∧
    ((-8:ℂ) * atom 2 4 1) + ((16:ℂ) * atom 2 6 0) + ((8:ℂ) * atom 2 6 1) + ((16:ℂ) * atom 2 12 0) + ((-8:ℂ) * atom 2 12 1) + ((8:ℂ) * atom 2 12 2) + ((-8:ℂ) * atom 2 12 3) + (atom 2 16 7) = 0 := by

  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1/2*I+1/2) (by decide : 0 < 2)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (1/2*I+1/2) (by decide : 0 < 2)
  have h₀ : u^2 = (⟨1/2,-1/2⟩:ℂ) := by
    rw [hu]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  have h₁ : t^2 = (⟨1/2,1/2⟩:ℂ) := by
    rw [ht]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  have hA := Binary.odd_identity h₀
  have hB := Reflection.reflected h₁
  have ca : (⟨1/2,1/2⟩:ℂ) = (1+I)/2 := by apply Complex.ext <;> norm_num
  have cb : (⟨1/2,-1/2⟩:ℂ) = (1-I)/2 := by apply Complex.ext <;> norm_num
  have cc : (⟨1/2,0⟩:ℂ) = 1/2 := by apply Complex.ext <;> norm_num
  simp only [Binary.oddLog,ca,cb,cc] at hA hB
  obtain ⟨inj,hw⟩ := pair hu (fun e => by
    have he := congrArg Complex.re e
    norm_num [Complex.mul_re,Complex.mul_im] at he)
  obtain ⟨inv,hv⟩ := pair ht (fun e => by
    have he := congrArg Complex.re e
    norm_num [Complex.mul_re,Complex.mul_im] at he)
  constructor
  · calc
      _ = ((-2:ℂ) * atom 2 4 0) + ((2:ℂ) * atom 2 6 0 + (2:ℂ) * atom 2 6 1) + ((2:ℂ) * atom 2 12 0 + (1:ℂ) * atom 2 12 2 + (-1:ℂ) * atom 2 12 3) + ((1:ℂ) * atom 2 16 2) := by ring
      _ = 0 := by
        rw [row2_0_4 _ inj hw _ inv hv,
        row2_0_6 _ inj hw _ inv hv,
        row2_0_12 _ inj hw _ inv hv,
        row2_0_16 _ inj hw _ inv hv]
        norm_num [Fin.sum_univ_two]
        ring_nf at hA hB ⊢
        linear_combination 2*(1+I)*u*hA + 2*(1-I)*t*hB
  · calc
      _ = ((-8:ℂ) * atom 2 4 1) + ((16:ℂ) * atom 2 6 0 + (8:ℂ) * atom 2 6 1) + ((16:ℂ) * atom 2 12 0 + (-8:ℂ) * atom 2 12 1 + (8:ℂ) * atom 2 12 2 + (-8:ℂ) * atom 2 12 3) + ((1:ℂ) * atom 2 16 7) := by ring
      _ = 0 := by
        rw [row2_1_4 _ inj hw _ inv hv,
        row2_1_6 _ inj hw _ inv hv,
        row2_1_12 _ inj hw _ inv hv,
        row2_1_16 _ inj hw _ inv hv]
        norm_num [Fin.sum_univ_two]
        ring_nf at hA hB ⊢
        linear_combination 16*I*u*hA - 16*I*t*hB

#print axioms exposed2

theorem exposed3 :
    ((-2:ℂ) * atom 3 0 1) + ((-3:ℂ) * atom 3 2 1) + (atom 3 4 1) = 0 ∧
    ((12:ℂ) * atom 3 0 1) + ((12:ℂ) * atom 3 2 1) + ((4:ℂ) * atom 3 6 1) + ((-8:ℂ) * atom 3 16 0) + ((8:ℂ) * atom 3 16 1) + ((-4:ℂ) * atom 3 16 2) + ((-2:ℂ) * atom 3 16 3) + ((2:ℂ) * atom 3 16 4) + ((-1:ℂ) * atom 3 16 6) + (atom 3 16 7) = 0 := by

  obtain ⟨w,inj,hw,hs⟩ := roots (by decide : 1 < 3) (q:=1/2) (by norm_num)
  have ca : Cube.a = 1+I := by apply Complex.ext <;> norm_num [Cube.a]
  have cb : Cube.b = 1-I := by apply Complex.ext <;> norm_num [Cube.b]
  have cc : Cube.c = (1+I)/2 := by apply Complex.ext <;> norm_num [Cube.c]
  have cd : Cube.d = (1-I)/2 := by apply Complex.ext <;> norm_num [Cube.d]
  have hL (i) := Cube.log_rows (w:=w i) (by rw [hw]; apply Complex.ext <;> norm_num)
  have hA (i) : log (1-w i) + log (1+w i) = log (Cube.A (w i)) := by
    have hn : ‖w i‖ < 1 := by
      by_contra! e
      have he : 1 ≤ ‖w i‖^3 := one_le_pow₀ e
      rw [← norm_pow,hw] at he
      norm_num at he
    have hh := abs_lt.mp ((Complex.abs_re_le_norm (w i)).trans_lt hn)
    rw [combine (z:=1-w i) (w:=1+w i) (by rw [Complex.sub_re,Complex.one_re];linarith [hh.2])
      (by rw [Complex.add_re,Complex.one_re];linarith [hh.1])]
    congr 1
    unfold Cube.A
    ring
  constructor
  · calc
      _ = ((-2:ℂ) * atom 3 0 1) + ((-3:ℂ) * atom 3 2 1) + ((1:ℂ) * atom 3 4 1) := by ring
      _ = 0 := by
        rw [row3_0_0 w inj hw,
        row3_0_2 w inj hw,
        row3_0_4 w inj hw]
        simp only [← Finset.sum_add_distrib]
        refine Eq.trans (b:=∑ j, (-2*w j)*log (3/4)) (sum_congr rfl ?_) ?_
        · intro j _
          have he := (hL j).1
          simp only [Cube.P,ca,cb] at he
          ring_nf at he ⊢
          linear_combination -2*w j*he
        · rw [← Finset.sum_mul,← Finset.mul_sum,hs,mul_zero,zero_mul]
  · calc
      _ = ((12:ℂ) * atom 3 0 1) + ((12:ℂ) * atom 3 2 1) + ((4:ℂ) * atom 3 6 1) + ((-8:ℂ) * atom 3 16 0 + (8:ℂ) * atom 3 16 1 + (-4:ℂ) * atom 3 16 2 + (-2:ℂ) * atom 3 16 3 + (2:ℂ) * atom 3 16 4 + (-1:ℂ) * atom 3 16 6 + (1:ℂ) * atom 3 16 7) := by ring
      _ = 0 := by
        rw [row3_1_0 w inj hw,
        row3_1_2 w inj hw,
        row3_1_6 w inj hw,
        row3_1_16 w inj hw]
        simp only [← Finset.sum_add_distrib]
        refine Eq.trans (b:=∑ j, (8*w j)*log (3/8)) (sum_congr rfl ?_) ?_
        · intro j _
          have he := (hL j).2
          simp only [Cube.D,Cube.Q,ca,cb,cc,cd] at he
          have ha := hA j
          ring_nf at he ⊢
          linear_combination 8*w j*he + 24*w j*ha
        · rw [← Finset.sum_mul,← Finset.mul_sum,hs,mul_zero,zero_mul]

#print axioms exposed3

theorem exposed5 :
    ((-3:ℂ) * atom 5 0 1) + (atom 5 2 1) + ((8:ℂ) * atom 5 4 0) + ((-4:ℂ) * atom 5 4 1) + ((-10:ℂ) * atom 5 6 0) + ((-5:ℂ) * atom 5 6 1) + ((-1:ℂ) * atom 5 8 1) + ((-4:ℂ) * atom 5 12 0) + ((2:ℂ) * atom 5 12 1) + ((-2:ℂ) * atom 5 12 2) + ((2:ℂ) * atom 5 12 3) = 0 := by

  obtain ⟨w,inj,hw,_⟩ := roots (by decide : 1 < 5) (q:=1/2) (by norm_num)
  have hs := Fifth.weighted hw (fun j => Fifth.right_half (hw j)) (secondSum inj hw)
  calc
    _ = ((-3:ℂ) * atom 5 0 1) + ((1:ℂ) * atom 5 2 1) + ((8:ℂ) * atom 5 4 0 + (-4:ℂ) * atom 5 4 1) + ((-10:ℂ) * atom 5 6 0 + (-5:ℂ) * atom 5 6 1) + ((-1:ℂ) * atom 5 8 1) + ((-4:ℂ) * atom 5 12 0 + (2:ℂ) * atom 5 12 1 + (-2:ℂ) * atom 5 12 2 + (2:ℂ) * atom 5 12 3) := by ring
    _ = 0 := by
      rw [row5_0_0 w inj hw,
      row5_0_2 w inj hw,
      row5_0_4 w inj hw,
      row5_0_6 w inj hw,
      row5_0_8 w inj hw,
      row5_0_12 w inj hw]
      simp only [← Finset.sum_add_distrib]
      refine Eq.trans (sum_congr rfl ?_) hs
      intro j _
      unfold Fifth.row Fifth.P
      ring_nf

#print axioms exposed5
end BBP.Zero.Images
end
