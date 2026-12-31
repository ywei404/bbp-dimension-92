import ForceOrbit
import ForceCandidates

/-! # The forced factors for c = 3 -/

noncomputable section
namespace BBP.Forced
open Polynomial BBP.Upper.Frob
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def S3 (z : ℂ) := -z^6 + 2*z^2

theorem sq_S3 {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    (S3 z)^2 = (((3:ℚ)/1:ℚ) : ℂ) := by
  norm_num [S3]
  linear_combination (z^4 - 3) * cyclo_relation hz

def F3_10 : ℚ[X] := X^2 + (C (3)*X + C (3))

theorem F3_10_degree : F3_10.Monic ∧ F3_10.natDegree = 2 := by
  unfold F3_10
  apply monic_degree
  compute_degree
  norm_num

theorem F3_10_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S3 z * z^10) F3_10 = 0 := by
  have e : S3 z * z^10 = z^4 - 2 := by
    unfold S3
    linear_combination (-z^8 + z^4 + 2) * cyclo_relation hz
  rw [e]
  norm_num [F3_10]
  linear_combination (1) * cyclo_relation hz

theorem F3_10_factor : Irreducible F3_10 ∧ F3_10 ∣ X^24 - C ((3:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S3 hz
  have hs : S3 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F3_10_degree.1
    (F3_10_root hz) (by rw [F3_10_degree.2]; decide +kernel)
  simpa using ho

theorem F3_10_forced {H : ℚ[X]} (h : Retained 5 3 H) : F3_10 ∣ H := by
  apply h.dvd (p:=7) (by decide) (by norm_num)
    F3_10_degree.1 F3_10_factor.1 F3_10_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F3_10]

#print axioms F3_10_factor
#print axioms F3_10_forced

def F3_4 : ℚ[X] := X^4 + (C (3)*X^2 + C (9))

theorem F3_4_degree : F3_4.Monic ∧ F3_4.natDegree = 4 := by
  unfold F3_4
  apply monic_degree
  compute_degree
  norm_num

theorem F3_4_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S3 z * z^4) F3_4 = 0 := by
  have e : S3 z * z^4 = z^6 + z^2 := by
    unfold S3
    linear_combination (-z^2) * cyclo_relation hz
  rw [e]
  norm_num [F3_4]
  linear_combination (z^16 + 5*z^12 + 10*z^8 + 12*z^4 + 9) * cyclo_relation hz

theorem F3_4_factor : Irreducible F3_4 ∧ F3_4 ∣ X^24 - C ((3:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S3 hz
  have hs : S3 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F3_4_degree.1
    (F3_4_root hz) (by rw [F3_4_degree.2]; decide +kernel)
  simpa using ho

theorem F3_4_forced {H : ℚ[X]} (h : Retained 5 3 H) : F3_4 ∣ H := by
  apply h.dvd (p:=13) (by decide) (by norm_num)
    F3_4_degree.1 F3_4_factor.1 F3_4_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F3_4]

#print axioms F3_4_factor
#print axioms F3_4_forced

def F3_1 : ℚ[X] := X^8 + (C (-9)*X^4 + C (81))

theorem F3_1_degree : F3_1.Monic ∧ F3_1.natDegree = 8 := by
  unfold F3_1
  apply monic_degree
  compute_degree
  norm_num

theorem F3_1_root {z : ℂ} (hz : IsPrimitiveRoot z 24) :
    aeval (S3 z * z^1) F3_1 = 0 := by
  have e : S3 z * z^1 = -z^7 + 2*z^3 := by
    unfold S3
    ring
  rw [e]
  norm_num [F3_1]
  linear_combination (z^48 - 15*z^44 + 96*z^40 - 337*z^36 + 687*z^32 - 768*z^28 + 337*z^24 + 72*z^20 + 63*z^16 - 225*z^12 + 81*z^4 + 81) * cyclo_relation hz

theorem F3_1_factor : Irreducible F3_1 ∧ F3_1 ∣ X^24 - C ((3:ℚ)^12) := by
  have hz := Complex.isPrimitiveRoot_exp 24 (by decide)
  have he := sq_S3 hz
  have hs : S3 (Complex.exp (2*Real.pi*Complex.I/(24:ℕ))) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  have ho := orbit_factor hz he hs (by unfold fourRadices; decide) F3_1_degree.1
    (F3_1_root hz) (by rw [F3_1_degree.2]; decide +kernel)
  simpa using ho

theorem F3_1_forced {H : ℚ[X]} (h : Retained 5 3 H) : F3_1 ∣ H := by
  apply h.dvd (p:=73) (by decide) (by norm_num)
    F3_1_degree.1 F3_1_factor.1 F3_1_factor.2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [F3_1]

#print axioms F3_1_factor
#print axioms F3_1_forced

def D3 : ℚ[X] := F3_10 * F3_4 * F3_1

def G3 : ℚ[X] := X^10 + C (-3)*X^9 + C (3)*X^8 + C (-81)*X^2 + C (243)*X + C (-243)

theorem D3_degree : D3.Monic ∧ D3.natDegree = 14 := by
  refine ⟨((F3_10_degree.1.mul F3_4_degree.1).mul F3_1_degree.1),?_⟩
  unfold D3
  rw [(F3_10_degree.1.mul F3_4_degree.1).natDegree_mul F3_1_degree.1,
      F3_10_degree.1.natDegree_mul F3_4_degree.1,
      F3_10_degree.2, F3_4_degree.2, F3_1_degree.2]

theorem D3_complement : X^24 - C ((3:ℚ)^12) = D3 * G3 := by
  apply Polynomial.funext
  intro x
  norm_num [D3,G3,F3_10,F3_4,F3_1]
  ring

theorem G3_one : G3.eval 1 = (-80:ℚ) := by norm_num [G3]

theorem D3_forced {H : ℚ[X]} (h : Retained 5 3 H) : D3 ∣ H := by
  have hsep := separable_X_pow_sub_C ((3:ℚ)^12) (n:=24) (by norm_num) (by norm_num)
  rw [D3_complement] at hsep
  have hD := hsep.of_mul_left
  unfold D3 at hD ⊢
  refine hD.isCoprime.mul_dvd ?_ (F3_1_forced h)
  refine hD.of_mul_left.isCoprime.mul_dvd ?_ (F3_4_forced h)
  exact F3_10_forced h

#print axioms D3_degree
#print axioms D3_complement
#print axioms D3_forced

end BBP.Forced
end
