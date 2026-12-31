import LogGridTest
import LogGridBridge

/-! # Odd tests as real linear forms on coefficient arrays -/
noncomputable section
namespace BBP.LogGrid
open BBP.Prime13 BBP.SmallKernel Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384

variable {A B C : ℕ → ℚ} {h a : ℕ} {ρ : ℝ} {q r : ℚ}

theorem odd_congr (a : ℕ) (ρ : ℝ) (he : array (120*h) A = array (120*h) B) :
    odd h a ρ A = odd h a ρ B := by
  unfold odd
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hh := congrFun he ⟨j-1,by omega⟩
  simp only [array,Nat.sub_add_cancel h₁] at hh
  rw [hh]

theorem odd_pair (a : ℕ) (ρ : ℝ)
    (he : array (120*h) A = q • array (120*h) B + r • array (120*h) C) :
    odd h a ρ A = q * odd h a ρ B + r * odd h a ρ C := by
  unfold odd
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hh := congrFun he ⟨j-1,by omega⟩
  simp only [array,Nat.sub_add_cancel h₁,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [hh]
  push_cast
  ring

theorem odd_single (a : ℕ) (ρ : ℝ)
    (he : array (120*h) A = q • array (120*h) B) :
    odd h a ρ A = q * odd h a ρ B := by
  unfold odd
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hh := congrFun he ⟨j-1,by omega⟩
  simp only [array,Nat.sub_add_cancel h₁,Pi.smul_apply,smul_eq_mul] at hh
  rw [hh]
  push_cast
  ring

namespace Test
theorem odd_eq (hh : 0 < h) (a : ℕ) (ρ : ℝ) (p : CRT.Row) :
    odd h a ρ (CRT.block h p) =
      -((120*h:ℕ):ℝ) * (rad h a false ρ p - rad h a true ρ p) := by
  rw [CRT.block_packet hh,odd,rad,rad,← sum_sub_distrib,mul_sum]
  simp only [BBP.Upper.Endpoint.packet,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,
    Rat.cast_sum,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hm' : Rank.apart h k ∈ Icc 1 (120*h) := by
    have hle := Nat.mul_le_mul_left h (show k+1 ≤ 120 from mem_range.mp hk)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h 120] at hle
    rw [mem_Icc,Rank.apart]
    omega
  rw [sum_eq_single_of_mem _ hm']
  · rw [ite_eq_left rfl]
    have hk' : (Rank.apart h k - 1)/h = k := by
      rw [Rank.apart,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hh]
    simp only [hk',pos,sg,Bool.false_eq_true,ite_false,ite_true]
    split <;> push_cast <;> ring
  intro j _ hj
  rw [ite_eq_right hj,Rat.cast_zero,mul_zero,zero_mul,zero_mul]

#print axioms odd_eq
end Test
end BBP.LogGrid
end
