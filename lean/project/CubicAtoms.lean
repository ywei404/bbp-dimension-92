import CubicAngle
import Coord

/-! # Rational power expansions and the two moments of a dilated geometric sequence -/
noncomputable section
namespace BBP.Angle
open BBP.Second BBP.Evaluations Complex
set_option maxHeartbeats 2000000

def atom (m : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if m ∣ n then (m:ℂ)^2 * z^(n/m) else 0

theorem atom_powers {m : ℕ} (hm : 0 < m) (z : ℂ) : RationalPowers (atom m z) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  let ζ := Complex.exp (2 * Real.pi * I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨Fin m,inferInstance,fun i => x*ζ^i.val,fun _ => m,?_⟩
  intro n _
  have he := BBP.Analytic.orthogonality hm hζ n 0
  simp only [pow_zero,div_one] at he
  have hpow (k : ℕ) : (x*ζ^k)^n = x^n * (ζ^n)^k := by
    rw [mul_pow,← pow_mul,Nat.mul_comm k n,pow_mul]
  simp only [hpow,Rat.cast_natCast,← Finset.mul_sum,Fin.sum_univ_eq_sum_range,he,atom]
  have hdv : n % m = 0 % m ↔ m ∣ n := by rw [Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
  by_cases hd : m ∣ n
  · rw [ite_eq_left hd,ite_eq_left (hdv.mpr hd),← hx,← pow_mul,
      Nat.mul_div_cancel' hd]
    ring
  rw [ite_eq_right hd,ite_eq_right (mt hdv.mp hd)]
  ring

private theorem lift_atom {m : ℕ} (hm : 0 < m) (z : ℂ) (k : ℕ) (x : ℂ)
    (h : HasSum (fun n : ℕ => (m:ℂ)^2 * z^n / ((m:ℂ)*n)^k) x) :
    HasSum (fun n : ℕ => atom m z n / (n:ℂ)^k) x := by
  have hi : Function.Injective (fun n => m*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hm e
  refine (hi.hasSum_iff (f:=fun n : ℕ => atom m z n / (n:ℂ)^k) ?_).mp ?_
  · intro n hn
    have hd : ¬ m ∣ n := by rintro ⟨j,rfl⟩; exact hn ⟨j,rfl⟩
    rw [atom,ite_eq_right hd,zero_div]
  simpa only [Function.comp_def,atom,ite_eq_left (dvd_mul_right m _),Nat.mul_div_cancel_left _ hm,
    Nat.cast_mul] using h

theorem atom_dilog {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => atom m z n / (n:ℂ)^2) (li2 z) := by
  apply lift_atom hm
  refine (li2_sum hz).congr_fun ?_
  intro n
  rw [mul_pow,mul_div_mul_left _ _ (by positivity : (m:ℂ)^2 ≠ 0)]

theorem atom_log {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => atom m z n / (n:ℂ)) (-(m:ℂ)*log (1-z)) := by
  suffices h : HasSum (fun n : ℕ => atom m z n / (n:ℂ)^1) (-(m:ℂ)*log (1-z)) by simpa using h
  apply lift_atom hm
  rw [neg_mul,← mul_neg]
  refine ((hasSum_taylorSeries_neg_log hz).mul_left (m:ℂ)).congr_fun ?_
  intro n
  rw [pow_one,pow_two,mul_assoc,mul_div_mul_left _ _ (by positivity : (m:ℂ) ≠ 0),mul_div_assoc]

def K (x : ℂ) (n : ℕ) : ℂ :=
  -26*atom 2 x n -54*atom 2 (-x) n -14*atom 4 (-x^2) n +
  16*(atom 1 ((1+I)*x^2) n + atom 1 ((1-I)*x^2) n) +
  4*(atom 5 (-(1+I)/2*x) n + atom 5 (-(1-I)/2*x) n)

theorem K_powers (x : ℂ) : RationalPowers (K x) := by
  have h₁ := ((atom_powers (m:=2) (by decide) x).smul (-26)).add
    ((atom_powers (m:=2) (by decide) (-x)).smul (-54))
  have h₂ := h₁.add ((atom_powers (m:=4) (by decide) (-x^2)).smul (-14))
  have h₃ := ((atom_powers (m:=1) (by decide) ((1+I)*x^2)).add
    (atom_powers (m:=1) (by decide) ((1-I)*x^2))).smul 16
  have h₄ := ((atom_powers (m:=5) (by decide) (-(1+I)/2*x)).add
    (atom_powers (m:=5) (by decide) (-(1-I)/2*x))).smul 4
  refine ((h₂.add h₃).add h₄).congr ?_
  intro n _
  simp only [Pi.add_apply,K]
  push_cast
  ring

#print axioms K_powers
#print axioms atom_dilog
#print axioms atom_log
end BBP.Angle
end
