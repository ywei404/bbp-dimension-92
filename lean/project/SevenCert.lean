import SevenZero
import SevenPowers
import CubicUnpacked

/-! # Joint logarithm and dilogarithm certificates
For D7 the fifth-root filter cuts out multiples of five. Its Fourier
coefficients are rational, as are the two coefficients in a real part.
Thus all seven primitive rows have rational weight certificates. -/
noncomputable section
namespace BBP.Seven
open BBP.Transform BBP.Second
open scoped ComplexConjugate

set_option maxHeartbeats 900000

theorem root_mask (m : ℕ) (hm : 0 < m) :
    RationalPowers (fun n : ℕ => if m ∣ n then (m:ℂ) else 0) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨Fin m, inferInstance, fun i => z^i.val, fun _ => 1, ?_⟩
  intro n hn
  have e := BBP.Analytic.orthogonality hm hz n 0
  simp only [pow_zero, div_one, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero] at e
  have he (i : ℕ) : (z^i)^n = (z^n)^i := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [Rat.cast_one,one_mul, he]
  rw [Fin.sum_univ_eq_sum_range (fun j => (z^n)^j), e]

theorem real_powers (z : ℂ) : RationalPowers (fun n : ℕ => ((z^n).re:ℂ)) := by
  apply (((RationalPowers.pure z).add (RationalPowers.pure (conj z))).smul (1/2)).congr
  intro n _
  simp only [Pi.add_apply,←map_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  generalize z^n = w
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring

theorem d7_powers : RationalPowers (fun n => (pack (-1024) 20 d7 n:ℂ)) := by
  have h₁ := ((RationalPowers.pure 1).smul 15).add ((RationalPowers.pure (-1)).smul 10)
  have h₂ := ((RationalPowers.pure (-1)).mul (root_mask 5 (by decide))).smul (-5)
  apply (((h₁.add h₂).smul (16/3)).mul (real_powers BBP.Evaluations.z7)).congr
  intro n hn
  have e := congrArg (fun x : ℝ => (x:ℂ)) (BBP.Evaluations.d7_unpacked n hn)
  simp only [Pi.mul_apply,Pi.add_apply,one_pow]
  by_cases h : 5 ∣ n
  · simp only [h,ite_true] at e ⊢
    push_cast at e ⊢
    rw [e]
    ring
  · simp only [h,ite_false] at e ⊢
    push_cast at e ⊢
    rw [e]
    ring

theorem cert (i : Row) : Cert (fun n => (pack (radix i) (length i) (vector i) n : ℂ)) 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact cert_of_powers d7_powers BBP.Evaluations.d7_unpacked_sum
  · rw [(first_six j).1,(first_six j).2,vector_pair]
    exact seq_cert j

theorem primitives (i : Row) :
    HasSum (term 1 (radix i) (length i) (vector i)) 0 ∧
    Cert (fun n => (pack (radix i) (length i) (vector i) n : ℂ)) 1 :=
  ⟨log_zeros i, cert i⟩

#print axioms primitives
end BBP.Seven
end
