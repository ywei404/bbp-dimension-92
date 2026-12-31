import OrbitBase

/-! Coordinates on the simultaneous sum of the three-dimensional blocks
and the Tate line. For the left Betti action, each coordinate is a
polynomial in the matrix entries of the automorphism. Its coefficients
are generally complex, even when the relation is algebraic. -/
noncomputable section
namespace BBP.Period

abbrev BMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev BettiGroup (N : ℕ) := (Fin N → BMatrixˣ) × ℂˣ
abbrev Coord (N : ℕ) := Option (Fin N × Fin 3 × Fin 3)
abbrev Coeff := ↥(algebraicClosure ℚ ℂ)

variable {N : ℕ} {X : Type}

def corner (M : Fin N → X → BMatrix) (j : Fin N) (Q : X) : ℂ := M j Q 0 2

def entries (M : Fin N → BMatrix) (t : ℂ) : Coord N → ℂ
  | none => t
  | some (j,i,k) => M j i k

def point (M : Fin N → X → BMatrix) (t : X → ℂ) (Q : X) : Coord N → ℂ :=
  entries (fun j => M j Q) (t Q)

def bettiEntries (g : BettiGroup N) : Coord N → ℂ :=
  entries (fun j => ↑(g.1 j)) g.2

def translate (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X)
    (g : BettiGroup N) : Coord N → ℂ :=
  entries (fun j => (g.1 j : BMatrix) * M j P) (g.2 * t P)

theorem translate_one (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X) :
    translate M t P 1 = point M t P := by
  simp [translate, point]

open MvPolynomial

/-- The pullback of a coordinate by the map g ↦ gP. -/
def translateVar (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X) :
    Coord N → MvPolynomial (Coord N) ℂ
  | none => MvPolynomial.X none * C (t P)
  | some (j,i,k) => ∑ r : Fin 3, MvPolynomial.X (some (j,i,r)) * C (M j P r k)

theorem translateVar_eval (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X)
    (g : BettiGroup N) (v : Coord N) :
    aeval (bettiEntries g) (translateVar M t P v) = translate M t P g v := by
  rcases v with _ | ⟨j,i,k⟩ <;>
    simp [translateVar, translate, bettiEntries, entries, Matrix.mul_apply]

def leftPolynomial (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X)
    (p : MvPolynomial (Coord N) Coeff) : MvPolynomial (Coord N) ℂ :=
  aeval (translateVar M t P) (MvPolynomial.map (algebraMap Coeff ℂ) p)

theorem leftPolynomial_eval (M : Fin N → X → BMatrix) (t : X → ℂ) (P : X)
    (p : MvPolynomial (Coord N) Coeff) (g : BettiGroup N) :
    aeval (bettiEntries g) (leftPolynomial M t P p) = aeval (translate M t P g) p := by
  unfold leftPolynomial
  rw [comp_aeval_apply]
  simp only [translateVar_eval]
  exact aeval_map_algebraMap ℂ _ _

def periodPolynomial (w : Fin N → Coeff) (c : Coeff) : MvPolynomial (Coord N) Coeff :=
  (∑ j, C (w j) * MvPolynomial.X (some (j,0,2))) + C c * (MvPolynomial.X none)^2

theorem periodPolynomial_eval (M : Fin N → X → BMatrix) (t : X → ℂ) (Q : X)
    (w : Fin N → Coeff) (c : Coeff) :
    aeval (point M t Q) (periodPolynomial w c) =
      (∑ j, (w j : ℂ) * corner M j Q) + (c : ℂ) * (t Q)^2 := by
  simp [periodPolynomial, point, entries, corner]

def PolynomialPeriod (P : X) (M : Fin N → X → BMatrix) (t : X → ℂ) : Prop :=
  ∀ p : MvPolynomial (Coord N) Coeff, aeval (point M t P) p = 0 →
    ∀ Q : X, aeval (point M t Q) p = 0

theorem PolynomialPeriod.linear {P : X} {M : Fin N → X → BMatrix} {t : X → ℂ}
    (h : PolynomialPeriod P M t) : LinearPeriod P (corner M) t := by
  intro w c hw hc he Q
  let W : Fin N → Coeff := fun j => ⟨w j,mem_algebraicClosure_iff.mpr (hw j)⟩
  let C₀ : Coeff := ⟨c,mem_algebraicClosure_iff.mpr hc⟩
  have h0 : aeval (point M t P) (periodPolynomial W C₀) = 0 := by
    rw [periodPolynomial_eval]
    exact he
  have h1 := h _ h0 Q
  rw [periodPolynomial_eval] at h1
  exact h1

#print axioms leftPolynomial_eval
#print axioms PolynomialPeriod.linear
end BBP.Period
end

