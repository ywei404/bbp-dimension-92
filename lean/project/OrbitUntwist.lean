import OrbitDirect

/-! A variant allowing the geometric summands to be presented *with*
their Tate twists. The Tate line is included in the same direct sum.
Polynomial relations can be transported through untwisting by clearing
a single common power of its coordinate. -/
noncomputable section
namespace BBP.Period
open MvPolynomial

variable {N : ℕ} {X : Type} {P : X} {M : Fin N → X → BMatrix} {t : X → ℂ}

def tateTwist (A : Fin N → BMatrix) (a : ℂ) : Fin N → BMatrix := fun j => a • A j

theorem tateTwist_mul (A B : Fin N → BMatrix) (a b : ℂ) :
    (fun j => tateTwist A a j * tateTwist B b j) =
      tateTwist (fun j => A j * B j) (a*b) := by
  funext j
  simp only [tateTwist,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm b a]

/-- Homogenization in the Tate coordinate. This identity is polynomial
and holds even at zero. Only the converse use requires nonvanishing. -/
theorem clear_tate (p : MvPolynomial (Coord N) Coeff) :
    ∃ (d : ℕ) (q : MvPolynomial (Coord N) Coeff),
    ∀ (A : Fin N → BMatrix) (a : ℂ),
      aeval (entries (tateTwist A a) a) q = a^d * aeval (entries A a) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨d,p',hp'⟩ := hp
    obtain ⟨e,q',hq'⟩ := hq
    refine ⟨d+e,MvPolynomial.X none ^ e * p' + MvPolynomial.X none ^ d * q',?_⟩
    intro A a
    rw [map_add,map_mul,map_mul,hp',hq',map_pow,map_pow,aeval_X,map_add,pow_add]
    simp only [entries]
    ring
  | mul_X p v hp =>
    obtain ⟨d,q,hq⟩ := hp
    rcases v with _ | ⟨j,i,k⟩
    · refine ⟨d,q * MvPolynomial.X none,?_⟩
      intro A a
      rw [map_mul,hq,map_mul,aeval_X,aeval_X]
      simp only [entries,mul_assoc]
    · refine ⟨d+1,q * MvPolynomial.X (some (j,i,k)),?_⟩
      intro A a
      rw [map_mul,hq,map_mul,aeval_X,aeval_X,pow_succ]
      simp only [entries,tateTwist,Matrix.smul_apply,smul_eq_mul]
      ring

def twistedAction (g : BettiGroup N) : BigMatrix N :=
  directSumMatrix (tateTwist (fun j => (g.1 j : BMatrix)) g.2) g.2

namespace BettiSystem
variable (s : BettiSystem P M t)

def TwistedOrbitAssertion : Prop :=
  MatrixOrbit s.dyadic twistedAction
    (directSumMatrix (tateTwist (fun j => M j P) (t P)) (t P))

theorem orbit_of_twisted (ht : t P ≠ 0) (h : s.TwistedOrbitAssertion) :
    s.OrbitAssertion := by
  rintro _ ⟨g,hg,rfl⟩
  rw [mem_zeroLocus_iff]
  intro p hp
  have h0 : aeval (entries (fun j => M j P) (t P)) p = 0 :=
    mem_vanishingIdeal_iff.mp hp _ (Set.mem_singleton _)
  obtain ⟨d,q,hq⟩ := clear_tate p
  have he := h (rename blockIndex q) (by rw [blockIndex_eval,hq,h0,mul_zero]) g hg
  rw [twistedAction,directSum_mul,tateTwist_mul,blockIndex_eval,hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (mul_ne_zero g.2.ne_zero ht))

end BettiSystem

theorem linear_of_twisted_orbit (s : BettiSystem P M t) (ht : t P ≠ 0)
    (ho : s.TwistedOrbitAssertion) (hd : s.DensityAssertion) :
    LinearPeriod P (corner M) t :=
  linear_of_orbit s (s.orbit_of_twisted ht ho) hd

#print axioms tateTwist_mul
#print axioms clear_tate
#print axioms BettiSystem.orbit_of_twisted
#print axioms linear_of_twisted_orbit
end BBP.Period
end

