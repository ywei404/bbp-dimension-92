import ForceOrbit
import ForceCandidates

/-! # The forced factors for c = (3/2) -/

noncomputable section
namespace BBP.Forced
open Polynomial BBP.Upper.Frob
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def S32 (z : ℂ) := -z^7 + 1/2*z^5 + 1/2*z^3 + 1/2*z

theorem sq_S32 {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    (S32 z)^2 = (((3:ℚ)/2:ℚ) : ℂ) := by
  norm_num [S32]
  linear_combination (z^6 - z^4 + 1/4*z^2 - 3/2) * cyclo_relation hz

def F32_3 : ℚ[X] := X^4 + (C (9/4))

theorem F32_3_degree : F32_3.Monic ∧ F32_3.natDegree = 4 := by
  unfold F32_3
  apply monic_degree
  compute_degree
  norm_num

theorem F32_3_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S32 z * z^3) F32_3 = 0 := by
  have e : S32 z * z^3 = -1/2*z^6 + z^4 + z^2 - 1/2 := by
    unfold S32
    linear_combination (-z^2 + 1/2) * cyclo_relation hz
  rw [e]
  norm_num [F32_3]
  linear_combination (1/16*z^16 - 1/2*z^14 + 17/16*z^12 + 3/4*z^10 - 4*z^8 + 3/4*z^6 + 53/16*z^4 - 1/2*z^2 + 37/16) * cyclo_relation hz

theorem F32_3_factor : Irreducible F32_3 ∧ F32_3 ∣ X^24 - C (((3/2):ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S32 hz
  have hs : S32 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F32_3_degree.1
    (F32_3_root hz) (by rw [F32_3_degree.2]; decide +kernel)
  simpa using ho

theorem F32_3_forced {H : ℚ[X]} (h : Retained 5 (3/2) H) : F32_3 ∣ H := by
  apply h.dvd (p:=13) (by decide) (by norm_num)
    F32_3_degree.1 F32_3_factor.1 F32_3_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F32_3]

#print axioms F32_3_factor
#print axioms F32_3_forced

def F32_2 : ℚ[X] := X^4 + (C (-3/2)*X^2 + C (9/4))

theorem F32_2_degree : F32_2.Monic ∧ F32_2.natDegree = 4 := by
  unfold F32_2
  apply monic_degree
  compute_degree
  norm_num

theorem F32_2_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S32 z * z^2) F32_2 = 0 := by
  have e : S32 z * z^2 = 1/2*z^7 - 1/2*z^5 + 1/2*z^3 + z := by
    unfold S32
    linear_combination (-z) * cyclo_relation hz
  rw [e]
  norm_num [F32_2]
  linear_combination (1/16*z^20 - 1/4*z^18 + 11/16*z^16 - 3/4*z^14 + 5/16*z^12 + 3/2*z^10 - 7/4*z^8 + 13/8*z^6 + 7/4*z^4 - 3/2*z^2 + 9/4) * cyclo_relation hz

theorem F32_2_factor : Irreducible F32_2 ∧ F32_2 ∣ X^24 - C (((3/2):ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S32 hz
  have hs : S32 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F32_2_degree.1
    (F32_2_root hz) (by rw [F32_2_degree.2]; decide +kernel)
  simpa using ho

theorem F32_2_forced {H : ℚ[X]} (h : Retained 5 (3/2) H) : F32_2 ∣ H := by
  apply h.dvd (p:=7) (by decide) (by norm_num)
    F32_2_degree.1 F32_2_factor.1 F32_2_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F32_2]

#print axioms F32_2_factor
#print axioms F32_2_forced

def F32_4 : ℚ[X] := X^4 + (C (3/2)*X^2 + C (9/4))

theorem F32_4_degree : F32_4.Monic ∧ F32_4.natDegree = 4 := by
  unfold F32_4
  apply monic_degree
  compute_degree
  norm_num

theorem F32_4_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S32 z * z^4) F32_4 = 0 := by
  have e : S32 z * z^4 = -1/2*z^7 + z^5 + z^3 - 1/2*z := by
    unfold S32
    linear_combination (-z^3 + 1/2*z) * cyclo_relation hz
  rw [e]
  norm_num [F32_4]
  linear_combination (1/16*z^20 - 1/2*z^18 + 17/16*z^16 + 3/4*z^14 - 4*z^12 + 3/4*z^10 + 53/16*z^8 - 1/8*z^6 + 13/16*z^4 + 3/8*z^2 + 9/4) * cyclo_relation hz

theorem F32_4_factor : Irreducible F32_4 ∧ F32_4 ∣ X^24 - C (((3/2):ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S32 hz
  have hs : S32 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F32_4_degree.1
    (F32_4_root hz) (by rw [F32_4_degree.2]; decide +kernel)
  simpa using ho

theorem F32_4_forced {H : ℚ[X]} (h : Retained 5 (3/2) H) : F32_4 ∣ H := by
  apply h.dvd (p:=19) (by decide) (by norm_num)
    F32_4_degree.1 F32_4_factor.1 F32_4_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F32_4]

#print axioms F32_4_factor
#print axioms F32_4_forced

def F32_7 : ℚ[X] := X^4 + (C (3)*X^3 + C (9/2)*X^2 + C (9/2)*X + C (9/4))

theorem F32_7_degree : F32_7.Monic ∧ F32_7.natDegree = 4 := by
  unfold F32_7
  apply monic_degree
  compute_degree
  norm_num

theorem F32_7_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S32 z * z^7) F32_7 = 0 := by
  have e : S32 z * z^7 = 1/2*z^6 + 1/2*z^4 + 1/2*z^2 - 1 := by
    unfold S32
    linear_combination (-z^6 + 1/2*z^4 - 1/2*z^2 + 1) * cyclo_relation hz
  rw [e]
  norm_num [F32_7]
  linear_combination (1/16*z^16 + 1/4*z^14 + 11/16*z^12 + 9/8*z^10 + 23/16*z^8 + 9/8*z^6 + 7/8*z^4 + 1/4*z^2 + 1/4) * cyclo_relation hz

theorem F32_7_factor : Irreducible F32_7 ∧ F32_7 ∣ X^24 - C (((3/2):ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S32 hz
  have hs : S32 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F32_7_degree.1
    (F32_7_root hz) (by rw [F32_7_degree.2]; decide +kernel)
  simpa using ho

theorem F32_7_forced {H : ℚ[X]} (h : Retained 5 (3/2) H) : F32_7 ∣ H := by
  apply h.dvd (p:=61) (by decide) (by norm_num)
    F32_7_degree.1 F32_7_factor.1 F32_7_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F32_7]

#print axioms F32_7_factor
#print axioms F32_7_forced

def D32 : ℚ[X] := F32_3 * F32_2 * F32_4 * F32_7

def G32 : ℚ[X] := X^8 + C (-3)*X^7 + C (9/2)*X^6 + C (-9/2)*X^5 + C (27/4)*X^3 + C (-81/8)*X^2 + C (81/8)*X + C (-81/16)

theorem D32_degree : D32.Monic ∧ D32.natDegree = 16 := by
  refine ⟨(((F32_3_degree.1.mul F32_2_degree.1).mul F32_4_degree.1).mul F32_7_degree.1),?_⟩
  unfold D32
  rw [((F32_3_degree.1.mul F32_2_degree.1).mul F32_4_degree.1).natDegree_mul F32_7_degree.1,
      (F32_3_degree.1.mul F32_2_degree.1).natDegree_mul F32_4_degree.1,
      F32_3_degree.1.natDegree_mul F32_2_degree.1,
      F32_3_degree.2, F32_2_degree.2, F32_4_degree.2, F32_7_degree.2]

theorem D32_complement : X^24 - C (((3/2):ℚ)^12) = D32 * G32 := by
  apply Polynomial.funext
  intro x
  norm_num [D32,G32,F32_3,F32_2,F32_4,F32_7]
  ring

theorem G32_one : G32.eval 1 = (-5/16:ℚ) := by norm_num [G32]

theorem D32_forced {H : ℚ[X]} (h : Retained 5 (3/2) H) : D32 ∣ H := by
  have hsep := separable_X_pow_sub_C (((3/2):ℚ)^12) (n:=24) (by norm_num) (by norm_num)
  rw [D32_complement] at hsep
  have hD := hsep.of_mul_left
  unfold D32 at hD ⊢
  refine hD.isCoprime.mul_dvd ?_ (F32_7_forced h)
  refine hD.of_mul_left.isCoprime.mul_dvd ?_ (F32_4_forced h)
  refine hD.of_mul_left.of_mul_left.isCoprime.mul_dvd ?_ (F32_2_forced h)
  exact F32_3_forced h

#print axioms D32_degree
#print axioms D32_complement
#print axioms D32_forced

end BBP.Forced
end
