import ForceOrbit
import ForceCandidates

/-! # The forced factors for c = 2 -/

noncomputable section
namespace BBP.Forced
open Polynomial BBP.Upper.Frob
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def S2 (z : ℂ) := -z^5 + z^3 + z

theorem sq_S2 {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    (S2 z)^2 = (((2:ℚ)/1:ℚ) : ℂ) := by
  norm_num [S2]
  linear_combination (z^2 - 2) * cyclo_relation hz

def F2_9 : ℚ[X] := X^2 + (C (2)*X + C (2))

theorem F2_9_degree : F2_9.Monic ∧ F2_9.natDegree = 2 := by
  unfold F2_9
  apply monic_degree
  compute_degree
  norm_num

theorem F2_9_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S2 z * z^9) F2_9 = 0 := by
  have e : S2 z * z^9 = z^6 - 1 := by
    unfold S2
    linear_combination (-z^6 + z^4 + 1) * cyclo_relation hz
  rw [e]
  norm_num [F2_9]
  linear_combination (z^4 + 1) * cyclo_relation hz

theorem F2_9_factor : Irreducible F2_9 ∧ F2_9 ∣ X^24 - C ((2:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S2 hz
  have hs : S2 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F2_9_degree.1
    (F2_9_root hz) (by rw [F2_9_degree.2]; decide +kernel)
  simpa using ho

theorem F2_9_forced {H : ℚ[X]} (h : Retained 3 2 H) : F2_9 ∣ H := by
  apply h.dvd (p:=5) (by decide) (by norm_num)
    F2_9_degree.1 F2_9_factor.1 F2_9_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F2_9]

#print axioms F2_9_factor
#print axioms F2_9_forced

def F2_4 : ℚ[X] := X^4 + (C (2)*X^2 + C (4))

theorem F2_4_degree : F2_4.Monic ∧ F2_4.natDegree = 4 := by
  unfold F2_4
  apply monic_degree
  compute_degree
  norm_num

theorem F2_4_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S2 z * z^4) F2_4 = 0 := by
  have e : S2 z * z^4 = z^7 + z := by
    unfold S2
    linear_combination (-z) * cyclo_relation hz
  rw [e]
  norm_num [F2_4]
  linear_combination (z^20 + z^16 + 4*z^14 + 4*z^10 + 5*z^8 + 2*z^6 + 5*z^4 + 2*z^2 + 4) * cyclo_relation hz

theorem F2_4_factor : Irreducible F2_4 ∧ F2_4 ∣ X^24 - C ((2:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S2 hz
  have hs : S2 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F2_4_degree.1
    (F2_4_root hz) (by rw [F2_4_degree.2]; decide +kernel)
  simpa using ho

theorem F2_4_forced {H : ℚ[X]} (h : Retained 3 2 H) : F2_4 ∣ H := by
  apply h.dvd (p:=7) (by decide) (by norm_num)
    F2_4_degree.1 F2_4_factor.1 F2_4_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F2_4]

#print axioms F2_4_factor
#print axioms F2_4_forced

def F2_5 : ℚ[X] := X^4 + (C (2)*X^3 + C (2)*X^2 + C (4)*X + C (4))

theorem F2_5_degree : F2_5.Monic ∧ F2_5.natDegree = 4 := by
  unfold F2_5
  apply monic_degree
  compute_degree
  norm_num

theorem F2_5_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S2 z * z^5) F2_5 = 0 := by
  have e : S2 z * z^5 = z^4 + z^2 - 1 := by
    unfold S2
    linear_combination (-z^2 + 1) * cyclo_relation hz
  rw [e]
  norm_num [F2_5]
  linear_combination (z^8 + 4*z^6 + 5*z^4 + 2*z^2 + 1) * cyclo_relation hz

theorem F2_5_factor : Irreducible F2_5 ∧ F2_5 ∣ X^24 - C ((2:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S2 hz
  have hs : S2 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F2_5_degree.1
    (F2_5_root hz) (by rw [F2_5_degree.2]; decide +kernel)
  simpa using ho

theorem F2_5_forced {H : ℚ[X]} (h : Retained 3 2 H) : F2_5 ∣ H := by
  apply h.dvd (p:=13) (by decide) (by norm_num)
    F2_5_degree.1 F2_5_factor.1 F2_5_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F2_5]

#print axioms F2_5_factor
#print axioms F2_5_forced

def D2 : ℚ[X] := F2_9 * F2_4 * F2_5

def G2 : ℚ[X] := X^14 + C (-4)*X^13 + C (6)*X^12 + C (-4)*X^11 + C (8)*X^9 + C (-16)*X^8 + C (32)*X^6 + C (-32)*X^5 + C (64)*X^3 + C (-192)*X^2 + C (256)*X + C (-128)

theorem D2_degree : D2.Monic ∧ D2.natDegree = 10 := by
  refine ⟨((F2_9_degree.1.mul F2_4_degree.1).mul F2_5_degree.1),?_⟩
  unfold D2
  rw [(F2_9_degree.1.mul F2_4_degree.1).natDegree_mul F2_5_degree.1,
      F2_9_degree.1.natDegree_mul F2_4_degree.1,
      F2_9_degree.2, F2_4_degree.2, F2_5_degree.2]

theorem D2_complement : X^24 - C ((2:ℚ)^12) = D2 * G2 := by
  apply Polynomial.funext
  intro x
  norm_num [D2,G2,F2_9,F2_4,F2_5]
  ring

theorem G2_one : G2.eval 1 = (-9:ℚ) := by norm_num [G2]

theorem D2_forced {H : ℚ[X]} (h : Retained 3 2 H) : D2 ∣ H := by
  have hsep := separable_X_pow_sub_C ((2:ℚ)^12) (n:=24) (by norm_num) (by norm_num)
  rw [D2_complement] at hsep
  have hD := hsep.of_mul_left
  unfold D2 at hD ⊢
  refine hD.isCoprime.mul_dvd ?_ (F2_5_forced h)
  refine hD.of_mul_left.isCoprime.mul_dvd ?_ (F2_4_forced h)
  exact F2_9_forced h

#print axioms D2_degree
#print axioms D2_complement
#print axioms D2_forced

end BBP.Forced
end
