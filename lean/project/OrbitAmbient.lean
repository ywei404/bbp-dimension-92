import OrbitUntwist

/-! Optional descent if the orbit input is applied before splitting the
geometric direct sum. Algebraic bases and split inclusions in the Betti
and de Rham realizations express the required comparison entries as
polynomials over the algebraic numbers. -/
noncomputable section
namespace BBP.Period
open MvPolynomial

variable {N n : ℕ} {X : Type} {P : X} {M : Fin N → X → BMatrix} {t : X → ℂ}

def toComplex {I J : Type} (A : Matrix I J Coeff) : Matrix I J ℂ :=
  A.map (algebraMap Coeff ℂ)

theorem toComplex_split (R : Matrix (Slot N) (Fin n) Coeff)
    (L : Matrix (Fin n) (Slot N) Coeff) (h : R * L = 1) :
    toComplex R * toComplex L = 1 := by
  have hmul : toComplex R * toComplex L = toComplex (R * L) := by
    ext i j
    simp [toComplex,Matrix.mul_apply]
  rw [hmul,h]
  ext i j
  by_cases hij : i = j <;> simp [toComplex,Matrix.one_apply,hij]

def ambientEntries (A : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ :=
  fun u => A u.1 u.2

def compressionVar (R : Matrix (Slot N) (Fin n) Coeff)
    (L : Matrix (Fin n) (Slot N) Coeff) (u : BigCoord N) :
    MvPolynomial (Fin n × Fin n) Coeff :=
  ∑ k, (∑ l, C (R u.1 l) * MvPolynomial.X (l,k)) * C (L k u.2)

theorem compression_eval (R : Matrix (Slot N) (Fin n) Coeff)
    (L : Matrix (Fin n) (Slot N) Coeff) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (BigCoord N) Coeff) :
    aeval (ambientEntries A) (aeval (compressionVar R L) p) =
      aeval (bigEntries (toComplex R * A * toComplex L)) p := by
  rw [comp_aeval_apply]
  have he : (fun u => aeval (ambientEntries A) (compressionVar R L u)) =
      bigEntries (toComplex R * A * toComplex L) := by
    funext u
    simp [compressionVar,ambientEntries,bigEntries,Matrix.mul_apply,toComplex]
  rw [he]

def twistedFrame (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X) : BigMatrix N :=
  directSumMatrix (tateTwist (fun j => M j P) (t P)) (t P)

/-- A simultaneous geometric direct summand as seen in algebraic bases.
The group acts on the Betti side. The comparison matrix therefore
has the de Rham inclusion on its right and the Betti inclusion on its left. -/
structure AmbientSummand (s : BettiSystem P M t) where
  n : ℕ
  compare : Matrix (Fin n) (Fin n) ℂ
  action : s.dyadic →* (Matrix (Fin n) (Fin n) ℂ)ˣ
  bettiIn : Matrix (Fin n) (Slot N) Coeff
  bettiOut : Matrix (Slot N) (Fin n) Coeff
  deRhamIn : Matrix (Fin n) (Slot N) Coeff
  deRhamOut : Matrix (Slot N) (Fin n) Coeff
  bettiSplit : bettiOut * bettiIn = 1
  deRhamSplit : deRhamOut * deRhamIn = 1
  natural : compare * toComplex deRhamIn = toComplex bettiIn * twistedFrame M t P
  stable : ∀ g : s.dyadic, (action g).val * toComplex bettiIn =
    toComplex bettiIn * twistedAction g.val

namespace AmbientSummand
variable {s : BettiSystem P M t} (e : AmbientSummand s)

/-- Only the period orbit assertion on the ambient system enters here. -/
def AmbientOrbitAssertion : Prop :=
  ∀ p : MvPolynomial (Fin e.n × Fin e.n) Coeff,
    aeval (ambientEntries e.compare) p = 0 →
    ∀ g : s.dyadic, aeval (ambientEntries ((e.action g).val * e.compare)) p = 0

theorem comparison_retract :
    toComplex e.bettiOut * e.compare * toComplex e.deRhamIn = twistedFrame M t P := by
  rw [Matrix.mul_assoc,e.natural,← Matrix.mul_assoc,toComplex_split _ _ e.bettiSplit,
    Matrix.one_mul]

theorem orbit_retract (g : s.dyadic) :
    toComplex e.bettiOut * ((e.action g).val * e.compare) * toComplex e.deRhamIn =
      twistedAction g.val * twistedFrame M t P := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,e.natural,
    ← Matrix.mul_assoc (e.action g).val,e.stable,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,toComplex_split _ _ e.bettiSplit,Matrix.one_mul]

theorem twisted_orbit (ho : e.AmbientOrbitAssertion) : s.TwistedOrbitAssertion := by
  intro p hp g hg
  have h0 : aeval (ambientEntries e.compare)
      (aeval (compressionVar e.bettiOut e.deRhamIn) p) = 0 := by
    rw [compression_eval,e.comparison_retract]
    exact hp
  have h := ho _ h0 ⟨g,hg⟩
  rw [compression_eval,e.orbit_retract] at h
  exact h

end AmbientSummand

theorem linear_of_ambient_orbit (s : BettiSystem P M t) (e : AmbientSummand s)
    (ht : t P ≠ 0) (ho : e.AmbientOrbitAssertion) (hd : s.DensityAssertion) :
    LinearPeriod P (corner M) t :=
  linear_of_twisted_orbit s ht (e.twisted_orbit ho) hd

#print axioms compression_eval
#print axioms AmbientSummand.comparison_retract
#print axioms AmbientSummand.orbit_retract
#print axioms AmbientSummand.twisted_orbit
#print axioms linear_of_ambient_orbit
end BBP.Period
end

