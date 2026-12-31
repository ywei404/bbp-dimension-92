import OrbitCoordinates

/-! Restricting a full period map to the finite tensor subcategory.
The comparison coordinates are regular functions on the latter.
The setup explicitly records faithful flatness of the restriction
and the isomorphism induced by comparison inversion. -/
noncomputable section
namespace BBP.Period
open MvPolynomial

variable {N : ℕ} {X : Type} {P : X} {M : Fin N → X → BMatrix} {t : X → ℂ}

/-- R is the coordinate ring of the selected comparison torsor,
A the full one and B the same full torsor in the reverse convention.
The structural facts are kept separate from the period conjecture. -/
structure FullSystem (P : X) (M : Fin N → X → BMatrix) (t : X → ℂ) where
  R : Type
  A : Type
  B : Type
  [ringR : CommRing R]
  [ringA : CommRing A]
  [ringB : CommRing B]
  [alg : Algebra Coeff R]
  coord : Coord N → R
  evaluation : X → R →ₐ[Coeff] ℂ
  values : ∀ Q v, evaluation Q (coord v) = point M t Q v
  pull : R →+* A
  restriction : pull.FaithfullyFlat
  inversion : A ≃+* B
  period : B →+* ℂ
  comparison : ∀ r, period (inversion (pull r)) = evaluation P r

attribute [instance] FullSystem.ringR FullSystem.ringA FullSystem.ringB FullSystem.alg

namespace FullSystem
variable (f : FullSystem P M t)

/-- The injectivity input from the cited preprint (Theorem 1.1(1)),
applied to the *full* comparison ring. -/
def PreprintAssertion : Prop := Function.Injective f.period

/-- Injectivity descends first through inversion and then through
faithfully flat pullback. -/
theorem restricted (inj : f.PreprintAssertion) : Function.Injective (f.evaluation P) := by
  intro r s h
  apply f.restriction.injective
  apply f.inversion.injective
  apply inj
  rw [f.comparison,f.comparison]
  exact h

theorem evaluate (Q : X) (p : MvPolynomial (Coord N) Coeff) :
    f.evaluation Q (aeval f.coord p) = aeval (point M t Q) p := by
  rw [comp_aeval_apply]
  simp only [f.values]

theorem polynomial (inj : f.PreprintAssertion) : PolynomialPeriod P M t := by
  intro p hp Q
  have h : aeval f.coord p = 0 := by
    apply f.restricted inj
    rw [f.evaluate,map_zero]
    exact hp
  rw [← f.evaluate Q p,h,map_zero]

end FullSystem

theorem linear_of_preprint (f : FullSystem P M t) (inj : f.PreprintAssertion) :
    LinearPeriod P (corner M) t :=
  (f.polynomial inj).linear

#print axioms FullSystem.restricted
#print axioms FullSystem.polynomial
#print axioms linear_of_preprint
end BBP.Period
end

