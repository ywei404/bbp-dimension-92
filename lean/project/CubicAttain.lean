import CubicTen

/-! # Attainment of every cubic multiplier and the signed companion formulas -/
noncomputable section
namespace BBP.Second
open BBP.Dimension (u)
open BBP.Mixed BBP.Transform BBP.Evaluations Real

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem term_congr {L s : ℕ} {B : ℚ} {A E : ℕ → ℚ} {x : ℝ}
    (h : HasSum (term s B L A) x) (he : ∀ j : Fin L, E (j.val+1) = A (j.val+1)) :
    HasSum (term s B L E) x := by
  apply h.congr_fun
  intro n
  rw [term,term]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := he ⟨j-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at e
  rw [e]

lemma u2 : (2:ℝ)^(2/3:ℝ) = u^2 := by
  rw [u, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem first_cubic_sum : HasSum (term 2 1048576 120 D9) (u*π^2) :=
  term_congr d9_sum (by decide +kernel)

theorem second_cubic_sum : HasSum (term 2 1048576 120 D10) (u^2*π^2) :=
  term_congr (by rw [← u2]; exact d10_sum : HasSum (term 2 1048576 120 coefD10) (u^2*π^2))
    (by decide +kernel)

theorem cubic_attained (x : ℝ) (hx : x ∈ cubicSpace) :
    ∃ v : ℕ → ℚ, HasSum (term 2 1048576 120 v) (x*π^2) := by
  have h : HasSum (term 2 16 8 D2) (π^2) := term_congr d2_sum (by decide +kernel)
  exact common_grid h.tsum_eq first_cubic_sum.tsum_eq second_cubic_sum.tsum_eq x hx

theorem two_block_cubic :
    value (-1024) 60 (signedBlock R21) + value 16 12 correction1 = 14/9 * (u * π^2) ∧
    value (-1024) 60 (signedBlock R22) + value 16 12 correction2 = 14/9 * (u^2 * π^2) := by
  have h1 : value 1048576 120 D9 = u * π^2 := first_cubic_sum.tsum_eq
  have h2 : value 1048576 120 D10 = u^2 * π^2 := second_cubic_sum.tsum_eq
  rw [D9_eq,D10_eq,h1,h2]
  exact ⟨rfl,rfl⟩

theorem seventh_family {m : ℕ} (hm : 0 < m) :
    HasSum (term 2 (-1024) (m*20) (pad 2 m d7)) (π^2) ∧
    ∀ i : BBP.Mix.Row, ¬ Lifts (BBP.Mix.len i) (BBP.Mix.base i) (m*20) (-1024) := by
  refine ⟨(pad_iff _ _ _ _ hm _).mpr d7_sum,fun i => no_paired_lift _ _ _ ?_⟩
  fin_cases i <;> decide +kernel

#print axioms first_cubic_sum
#print axioms second_cubic_sum
#print axioms cubic_attained
#print axioms two_block_cubic
#print axioms seventh_family
end BBP.Second
end
