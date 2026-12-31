import CubicSeven
/-! # Recovering the underlying coefficients from a signed block -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform

theorem unpack_real {B : ℚ} {L : ℕ} {A : ℕ → ℚ} {c : ℕ → ℝ} (hL : 0 < L)
    (hp : ∀ j, c (j+L) = (B:ℝ)⁻¹ * c j)
    (hc : ∀ j ∈ Finset.Icc 1 L, c j = (A j:ℝ)) (n : ℕ) (hn : 0 < n) :
    (pack B L A n : ℝ) = c n := by
  have he : n = L*((n-1)/L) + ((n-1)%L+1) := by
    have := Nat.mod_add_div (n-1) L
    omega
  have hj : (n-1)%L + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega,Nat.mod_lt _ hL⟩
  conv_lhs => rw [he,pack_at _ _ _ _ _ hj]
  conv_rhs => rw [he]
  push_cast
  generalize (n-1)/L = k
  induction k with
  | zero => simp [hc _ hj]
  | succ k ih =>
    rw [Nat.mul_succ,show L*k+L+((n-1)%L+1) = L*k+((n-1)%L+1)+L by omega,hp,← ih,pow_succ]
    ring

open private BBP.Evaluations.Seven.c BBP.Evaluations.Seven.period BBP.Evaluations.Seven.coeff BBP.Evaluations.Seven.blockSeries from CubicSeven

theorem d7_unpacked (n : ℕ) (hn : 0 < n) :
    (pack (-1024) 20 d7 n : ℝ) =
    (16/3) * (15 + 10*(-1:ℝ)^n - if 5 ∣ n then 25*(-1:ℝ)^n else 0) * (z7^n).re :=
  unpack_real (by decide) BBP.Evaluations.Seven.period BBP.Evaluations.Seven.coeff n hn

theorem d7_unpacked_sum : HasSum (fun n : ℕ => (pack (-1024) 20 d7 n : ℝ) / (n:ℝ)^2)
    (Real.pi^2) := by
  have h := BBP.Evaluations.Seven.blockSeries
  rw [Seven.evaluation,show (16:ℝ)/3 * (3*Real.pi^2/16) = Real.pi^2 by ring] at h
  refine h.congr_fun ?_
  intro n
  by_cases hn : n=0
  · simp [hn]
  rw [d7_unpacked n (by omega)]
  rfl

#print axioms d7_unpacked
#print axioms d7_unpacked_sum
end BBP.Evaluations
end
