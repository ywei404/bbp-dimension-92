import PeriodTwoInputs
import SummandProduct

/-! Section 23 with the actual maps of pairs. The assumed comparison
formula is on H² of the original pair tensored with H¹ of the torus.
The corresponding formula in the smooth H³ summand is derived. -/
noncomputable section
namespace BBP.Period
open BBP.Summand BBP.Summand.Model
open scoped TensorProduct
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

/-- Standard cohomological input, over a common comparison field.
There is no direct-summand hypothesis here. -/
structure RelativeData (z : ℂ) (M : BMatrix) (t : ℂ) where
  H : Theory ℂ
  op : Operations H z
  exactness : LongExact op
  products : Products op
  sheaves : DirectImages H z (diagram op)
  deRham : Diagram ℂ
  etale : Diagram ℂ
  d : Comparison (diagram op) deRham
  e : Comparison (diagram op) etale
  bb : Module.Basis (Fin 3) ℂ (H.H (basePair z true) 2)
  bt : Module.Basis Unit ℂ (H.H torus 1)
  bd : Module.Basis (Fin 3) ℂ deRham.twist
  comparison : ∀ k, d.twist.symm (bd k) =
    (∑ i, M i k • bb i) ⊗ₜ[ℂ] (t • bt ())

namespace RelativeData
variable {z : ℂ} {M : BMatrix} {t : ℂ} (r : RelativeData z M t)

def system : BBP.Summand.System ℂ z where
  theory := r.H
  betti := diagram r.op
  deRham := r.deRham
  etale := r.etale
  input := realization r.exactness r.products r.sheaves
  deRhamMap := r.d
  etaleMap := r.e

def index : Fin 3 × Unit ≃ Fin 3 where
  toFun := Prod.fst
  invFun i := (i,())
  left_inv := by rintro ⟨i,⟨⟩⟩;rfl
  right_inv _ := rfl

def twistedBasis : Module.Basis (Fin 3) ℂ (Twist r.H z) :=
  (r.bb.tensorProduct r.bt).reindex index

theorem twistedBasis_apply (i : Fin 3) : r.twistedBasis i =
    r.bb i ⊗ₜ[ℂ] r.bt () := by
  simp [twistedBasis,Module.Basis.reindex_apply,index]

theorem columns (k : Fin 3) : r.d.twist.symm (r.bd k) =
    ∑ i, (t • M) i k • r.twistedBasis i := by
  rw [r.comparison,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.twistedBasis_apply,Matrix.smul_apply,smul_eq_mul,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul',smul_smul,TensorProduct.smul_tmul']

def frame : DilogComparison z (t • M) where
  sys := r.system
  B := r.twistedBasis
  D := r.bd
  columns := r.columns

include r in
theorem occurrence : Occurs z (t • M) := occurs r.frame

end RelativeData

namespace Family
variable (s : Family)

abbrev RelativeModels :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B) (j : Fin N),
    RelativeData ((s.grid N B hn hb).node j)
      ((s.frame N B hn hb).M j (s.frame N B hn hb).P)
      ((s.frame N B hn hb).t (s.frame N B hn hb).P)

abbrev Groups :=
  ∀ (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < B),
    BettiSystem (s.frame N B hn hb).P (s.frame N B hn hb).M (s.frame N B hn hb).t

def geometric_data (R : s.RelativeModels) (G : s.Groups) : s.GeometricData :=
  fun N B hn hb => ⟨fun j => (R N B hn hb j).frame,G N B hn hb⟩

theorem from_relative_pairs (R : s.RelativeModels) (G : s.Groups)
    (ho : ∀ N B hn hb, GridData.Presented (s.frame N B hn hb) →
      (G N B hn hb).DirectOrbitAssertion)
    (hd : ∀ N B hn hb, (G N B hn hb).DensityAssertion) : Conclusion :=
  s.classification_of_two_inputs (s.geometric_data R G) ho hd

end Family
#print axioms RelativeData.columns
#print axioms RelativeData.occurrence
#print axioms Family.from_relative_pairs
end BBP.Period
end

