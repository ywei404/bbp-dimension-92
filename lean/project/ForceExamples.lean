import ForceProjection
import ForceDyadic
import ForceTernary
import ForceFraction

/-! # The three applications of the forced factor theorem in Section 6.1

The dimensions here concern the rational candidate spaces. The logarithmic
values of the resulting series may satisfy further linear relations. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 BBP.Transform Polynomial Module
set_option maxHeartbeats 1400000

variable {c : ℚ} {D : ℚ[X]} {p d a : ℕ} {u T : ℝ} {A : ℕ → ℚ}

/-- A representation at the specified target projects to the same value
on the residue of 2a. The polynomial H of this residue lies in the subspace
of all multiples of D of degree below 24. -/
def Application (d : ℕ) (c : ℚ) (D : ℚ[X]) : Prop :=
  ∀ (a : ℕ) (u T : ℝ) (A : ℕ → ℚ), u^(2*d) = (c:ℝ) → CyclotomicCoefficient (T:ℂ) →
    HasSum (term 1 (c^12) (d*24) A) (u^(2*a)*T*Real.pi) →
    HasSum (term 1 (c^12) (d*24) (filterResidue d (2*a) A)) (u^(2*a)*T*Real.pi) ∧
    compressed d (filterResidue d (2*a) A) ∈ candidates D

theorem selected_candidate (hd : d.Prime) (hc : 1 < c) (hp : p.Prime)
    (hc1 : c.num.natAbs.factorization p = 1) (hc2 : ¬ p ∣ c.den)
    (hm : D.Monic) (hf : ∀ {H : ℚ[X]}, Retained d c H → D ∣ H) :
    Application d c D := by
  intro a u T A hu hT hs
  have h := exact_projection hd hc hp hc1 hc2 hu hT hs
  refine ⟨h,(mem_candidates hm.ne_zero).mpr ⟨hf ?_,compressed_degree hd.pos _⟩⟩
  refine ⟨offset d a,filterResidue d (2*a) A,u^(2*a) * T,selected_shape hd.pos A a,?_,h⟩
  have he : (u:ℂ)^(2*d)=(c:ℂ) := by exact_mod_cast hu
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  exact ((rad_alg (Nat.mul_pos (by decide : 0<2) hd.pos) he).pow _).mul hT.1

theorem three_applications :
    Application 3 2 D2 ∧ Application 5 3 D3 ∧ Application 5 (3/2) D32 := by
  refine ⟨?_,?_,?_⟩
  · exact selected_candidate (p:=2) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by decide +kernel) D2_degree.1 D2_forced
  · exact selected_candidate (p:=3) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by decide +kernel) D3_degree.1 D3_forced
  · exact selected_candidate (p:=3) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by decide +kernel) D32_degree.1 D32_forced

theorem degree_dimension_table :
    D2.natDegree = 10 ∧ D3.natDegree = 14 ∧ D32.natDegree = 16 ∧
    finrank ℚ (candidates D2) = 14 ∧ finrank ℚ (candidates D3) = 10 ∧
    finrank ℚ (candidates D32) = 8 := by
  rw [dimension D2_degree.1.ne_zero,dimension D3_degree.1.ne_zero,
      dimension D32_degree.1.ne_zero,D2_degree.2,D3_degree.2,D32_degree.2]
  decide

theorem complement_values :
    G2.eval 1 = -9 ∧ G3.eval 1 = -80 ∧ G32.eval 1 = -5/16 := by
  exact ⟨G2_one,G3_one,G32_one⟩

theorem dyadic_expansion :
    D2 = C 32 + C 64*X + C 80*X^2 + C 80*X^3 + C 72*X^4 + C 56*X^5 +
      C 36*X^6 + C 20*X^7 + C 10*X^8 + C 4*X^9 + X^10 := by
  apply Polynomial.funext
  intro x
  norm_num [D2,F2_9,F2_4,F2_5]
  ring

#print axioms selected_candidate
#print axioms three_applications
#print axioms degree_dimension_table
#print axioms complement_values
#print axioms dyadic_expansion

end BBP.Forced
end
