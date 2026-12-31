import OrbitReduction

/-! Simultaneous orbit assertions in the full matrix of the direct sum.
There is one scalar slot for the Tate line and one block of size three
for each dilogarithm. Off-diagonal coordinates are present in the
ambient polynomial ring, even though they vanish in these frames. -/
noncomputable section
namespace BBP.Period
open MvPolynomial

abbrev Slot (N : ℕ) := Option (Fin N × Fin 3)
abbrev BigMatrix (N : ℕ) := Matrix (Slot N) (Slot N) ℂ
abbrev BigCoord (N : ℕ) := Slot N × Slot N

variable {N : ℕ} {X : Type} {P : X} {M : Fin N → X → BMatrix} {t : X → ℂ}

def directSumMatrix (A : Fin N → BMatrix) (a : ℂ) : BigMatrix N :=
  Matrix.of fun i k => match i,k with
  | none, none => a
  | some (j,r), some (l,u) => if j=l then A j r u else 0
  | _, _ => 0

theorem directSum_mul (A B : Fin N → BMatrix) (a b : ℂ) :
    directSumMatrix A a * directSumMatrix B b =
      directSumMatrix (fun j => A j * B j) (a*b) := by
  ext i k
  rcases i with _ | ⟨j,r⟩ <;> rcases k with _ | ⟨l,u⟩
  · simp [Matrix.mul_apply,Fintype.sum_option,directSumMatrix]
  · simp [Matrix.mul_apply,Fintype.sum_option,directSumMatrix]
  · simp [Matrix.mul_apply,Fintype.sum_option,directSumMatrix]
  · rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type]
    simp only [directSumMatrix,Matrix.of_apply,zero_mul,zero_add]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · by_cases h : j=l <;> simp [h,Matrix.mul_apply]
    · intro j' _ h
      simp [Ne.symm h]

def bigEntries (A : BigMatrix N) : BigCoord N → ℂ := fun u => A u.1 u.2

def blockIndex : Coord N → BigCoord N
  | none => (none, none)
  | some (j,i,k) => (some (j,i), some (j,k))

theorem blockIndex_eval (A : Fin N → BMatrix) (a : ℂ)
    (p : MvPolynomial (Coord N) Coeff) :
    aeval (bigEntries (directSumMatrix A a)) (rename blockIndex p) =
      aeval (entries A a) p := by
  rw [aeval_rename]
  have he : bigEntries (directSumMatrix A a) ∘ blockIndex = entries A a := by
    funext u
    rcases u with _ | ⟨j,i,k⟩ <;> simp [blockIndex,directSumMatrix,bigEntries,entries]
  rw [he]

/-- The preprint's orbit input applied to one full direct sum.
All its blocks are translated by the same group element. -/
def MatrixOrbit (G : Subgroup (BettiGroup N)) (ρ : BettiGroup N → BigMatrix N)
    (A : BigMatrix N) : Prop :=
  ∀ p : MvPolynomial (BigCoord N) Coeff, aeval (bigEntries A) p = 0 →
    ∀ g ∈ G, aeval (bigEntries (ρ g * A)) p = 0

def directAction (g : BettiGroup N) : BigMatrix N :=
  directSumMatrix (fun j => (g.1 j : BMatrix)) g.2

namespace BettiSystem
variable (s : BettiSystem P M t)

def DirectOrbitAssertion : Prop :=
  MatrixOrbit s.dyadic directAction (directSumMatrix (fun j => M j P) (t P))

theorem orbit_of_direct (h : s.DirectOrbitAssertion) : s.OrbitAssertion := by
  rintro _ ⟨g,hg,rfl⟩
  rw [mem_zeroLocus_iff]
  intro p hp
  have h0 : aeval (point M t P) p = 0 :=
    mem_vanishingIdeal_iff.mp hp _ (Set.mem_singleton _)
  have hd := h (rename blockIndex p) ((blockIndex_eval _ _ _).trans h0) g hg
  rw [directAction,directSum_mul,blockIndex_eval] at hd
  exact hd

end BettiSystem

theorem linear_of_direct_orbit (s : BettiSystem P M t)
    (ho : s.DirectOrbitAssertion) (hd : s.DensityAssertion) :
    LinearPeriod P (corner M) t :=
  linear_of_orbit s (s.orbit_of_direct ho) hd

#print axioms directSum_mul
#print axioms blockIndex_eval
#print axioms BettiSystem.orbit_of_direct
#print axioms linear_of_direct_orbit
end BBP.Period
end

