import LogGridOdd

/-! # The Fourier expansion of the positive dilogarithm progressions -/
noncomputable section
namespace BBP.LogGrid
open Finset BBP.Analytic
set_option maxHeartbeats 2100000
set_option maxRecDepth 16384
variable {ρ : ℝ} {h N : ℕ} {z : ℂ}

private theorem D_sum (hn : 0 < 120*h) (he : ρ^(2*h) = 1/2) (r : ℕ) :
    HasSum (fun n : ℕ => (if n%(120*h) = r%(120*h) then ρ^n else 0)/(n:ℝ)^2)
      (D h ρ (r%(120*h))) := by
  let N := 120*h
  let j := r%N
  have hj : j < N := Nat.mod_lt r hn
  let g (m : ℕ) := N*m+j
  have hg : Function.Injective g := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel hab)
  let f (n : ℕ) := (if n%N = j then ρ^n else 0)/(n:ℝ)^2
  have hf (n : ℕ) (hx : n ∉ Set.range g) : f n = 0 := by
    have hne : n%N ≠ j := by
      intro H
      apply hx
      exact ⟨n/N,by unfold g; rw [← H,Nat.add_comm,Nat.mod_add_div]⟩
    unfold f
    rw [ite_eq_right hne,zero_div]
  have he' : ρ^N = ((2:ℝ)^60)⁻¹ := by
    rw [show N = 2*h*60 by unfold N;omega,pow_mul,he,div_pow,one_pow,one_div]
  refine (hg.hasSum_iff hf).mp ?_
  let B : ℝ := (2^60)⁻¹
  have hB : B < 1 := by unfold B;norm_num
  have hB0 : 0 ≤ B := by unfold B;norm_num
  have hm : Summable (fun m : ℕ => B^m / (g m : ℝ)^2) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (summable_geometric_of_lt_one hB0 hB)
    by_cases h0 : g m = 0
    · simp only [h0,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
      positivity
    exact div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0))
  apply (hm.hasSum.mul_left (ρ^j)).congr_fun
  intro m
  have hmod : g m % N = j := by
    unfold g
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  rw [Function.comp_apply]
  unfold f
  rw [ite_eq_left hmod]
  unfold g
  rw [pow_add,pow_mul,he']
  unfold B
  ring

theorem D_fourier (hn : 0 < 120*h) (hz : IsPrimitiveRoot z (120*h))
    (he : ρ^(2*h) = 1/2) (r : ℕ) :
    HasSum (fun n : ℕ => (∑ i : Fin (120*h), (z^r)⁻¹^i.val *
      ((ρ:ℂ)*z^i.val)^n)/(n:ℂ)^2) ((120*h:ℕ) * (D h ρ (r%(120*h)) : ℂ)) := by
  apply ((Complex.hasSum_ofReal.mpr (D_sum hn he r)).mul_left ((120*h:ℕ):ℂ)).congr_fun
  intro n
  have heq (i : ℕ) : (z^r)⁻¹^i * ((ρ:ℂ)*z^i)^n =
      (ρ:ℂ)^n * (z^n/z^r)^i := by
    rw [mul_pow,← pow_mul z i n,Nat.mul_comm i n,pow_mul z n i,div_eq_mul_inv,mul_pow]
    ring
  simp only [heq,← mul_sum,Fin.sum_univ_eq_sum_range,orthogonality hn hz]
  by_cases hx : n%(120*h) = r%(120*h) <;> simp [hx]
  ring

#print axioms D_fourier
end BBP.LogGrid
end
