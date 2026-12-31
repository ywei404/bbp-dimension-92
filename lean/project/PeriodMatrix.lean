import PeriodCoordinates
import OrbitCoordinates

/-! The grading and the right torsor action in the three-step frames.
All entries are indexed from zero. The conjugate object has the same label. -/
noncomputable section
namespace BBP.Period
open scoped ComplexConjugate
open Complex
set_option maxHeartbeats 700000

def tau : ℂ := 2 * Real.pi * I

theorem tau_ne : tau ≠ 0 := by
  unfold tau
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

theorem tau_sq : tau ^ 2 = -4 * (Real.pi:ℂ)^2 := by
  unfold tau
  rw [mul_pow, I_sq]
  ring

theorem tau_bar : conj tau = -tau := by
  have he : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [tau,he]

def grade (a : ℂ) : BMatrix := Matrix.diagonal ![1,a,a^2]
def block (l d b : ℂ) : BMatrix := !![1, l, d; 0, tau, tau*b; 0, 0, tau^2]

theorem grade_col (M : BMatrix) (a : ℂ) (i : Fin 3) :
    (M * grade a) i 2 = M i 2 * a ^ 2 := by
  simp [grade, Matrix.mul_diagonal]

theorem last_column {l d b : ℂ} {U : BMatrix}
    (h : block l d b * U = (block l d b).map (fun z => conj z) * grade (-1)) :
    U 2 2 = 1 ∧ U 1 2 = -b-conj b := by
  have h₂ := congrArg (fun M : BMatrix => M 2 2) h
  have h₁ := congrArg (fun M : BMatrix => M 1 2) h
  simp [block,Matrix.mul_apply,Fin.sum_univ_succ,grade,Matrix.diagonal_apply,tau_bar] at h₂ h₁
  have hu : U 2 2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 tau_ne)
    simpa using h₂
  rw [hu] at h₁
  refine ⟨hu,mul_left_cancel₀ tau_ne ?_⟩
  linear_combination h₁

theorem var_entry (l d b : ℂ) (U : BMatrix) (hu : U 2 2 = 1) {a : ℂ} (ha : a ≠ 0) :
    (block l d b * grade a⁻¹ * U * grade a) 0 2 =
      d + a * l * U 1 2 + a^2 * U 0 2 := by
  rw [grade_col,Matrix.mul_apply]
  simp [Fin.sum_univ_succ,grade,Matrix.mul_diagonal,block,hu]
  field_simp
  ring

/-- The coordinate content of comparison points, with rationality,
conjugation, the grading action and the right torsor law made explicit.
The latter expresses that the comparison from A to B acts on every R. -/
structure Frame {N : ℕ} (X : Type) (l d b : Fin N → ℂ) where
  P : X
  M : Fin N → X → BMatrix
  t : X → ℂ
  matrix : ∀ j, M j P = block (l j) (d j) (b j)
  tate : t P = tau
  rational : RationalModel (corner M) t
  conjugate : ∃ C : X, (∀ j, M j C = (M j P).map (fun z => conj z)) ∧ t C = conj (t P)
  grading : ∀ Q : X, ∀ a : ℂ, a ≠ 0 →
    ∃ S : X, (∀ j, M j S = M j Q * grade a) ∧ t S = t Q * a
  action : ∀ A B : X, ∃ (U : Fin N → BMatrix) (c : ℂ),
    (∀ j, M j A * U j = M j B) ∧ t A * c = t B ∧
    ∀ R : X, ∃ S : X, (∀ j, M j S = M j R * U j) ∧ t S = t R * c

namespace Frame
variable {N : ℕ} {X : Type} {l d b : Fin N → ℂ} (f : Frame X l d b)

def L : Prop := LinearPeriod f.P (corner f.M) f.t

theorem corner_at (j : Fin N) : corner f.M j f.P = d j := by
  rw [corner,f.matrix]
  rfl

theorem variation :
    ∃ v : Fin N → ℂ, ∀ a : ℂ, a ≠ 0 → ∃ Q : X,
      f.t Q = tau ∧ ∀ j, corner f.M j Q =
        d j + a*l j*(-b j-conj (b j)) + a^2*v j := by
  obtain ⟨C,hC,ht⟩ := f.conjugate
  obtain ⟨B,hB,hB'⟩ := f.grading C (-1) (by norm_num)
  obtain ⟨U,c,hU,hc,act⟩ := f.action f.P B
  have he : c = 1 := by
    apply mul_left_cancel₀ tau_ne
    rw [← f.tate,hc,hB',ht,f.tate,tau_bar]
    ring
  have hu (j : Fin N) : U j 2 2 = 1 ∧ U j 1 2 = -b j-conj (b j) := by
    have h := hU j
    rw [hB,hC,f.matrix] at h
    exact last_column h
  refine ⟨fun j => U j 0 2,?_⟩
  intro a ha
  obtain ⟨R,hR,hR'⟩ := f.grading f.P a⁻¹ (inv_ne_zero ha)
  obtain ⟨S,hS,hS'⟩ := act R
  obtain ⟨Q,hQ,hQ'⟩ := f.grading S a ha
  refine ⟨Q,?_,?_⟩
  · rw [hQ',hS',hR',f.tate,he,mul_one,mul_assoc,inv_mul_cancel₀ ha,mul_one]
  intro j
  rw [corner,hQ,hS,hR,f.matrix,var_entry _ _ _ _ (hu j).1 ha,(hu j).2]

#print axioms last_column
#print axioms variation
end Frame
end BBP.Period
end

