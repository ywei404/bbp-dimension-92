import PeriodTests

/-! The grid hypothesis is only needed for positive bases.
A negative input is grouped once. Both tests descend to the given signed block. -/
noncomputable section
namespace BBP.Period
open BBP.Second BBP.Transform BBP.Grid
open BBP.Dimension (u)
set_option maxHeartbeats 800000

/-- A single comparison system on a positive grid, with (L). -/
def AtGrid (N : ℕ) (B : ℚ) : Prop :=
  ∃ (g : GridData N B) (X : Type) (f : g.Model X), f.L

def AllGrids : Prop := ∀ (N : ℕ) (B : ℚ), 0 < N → 1 < B → AtGrid N B

/-- An actual real algebraic multiplier in degree two, with neither test imposed. -/
def Numerical (x : ℝ) (N : ℕ) (B : ℚ) : Prop :=
  0 < N ∧ 1 < |B| ∧ IsAlgebraic ℚ x ∧
  ∃ A : ℕ → ℚ, HasSum (term 2 B N A) (x*Real.pi^2)

def actual : Set ℝ := {x | ∃ (N : ℕ) (B : ℚ), Numerical x N B}

variable {N : ℕ} {B : ℚ} {x : ℝ} {A : ℕ → ℚ}

theorem grouped (hn : 0 < N) {s : ℕ} {y : ℝ} (hs : HasSum (term s B N A) y) :
    HasSum (term s (B^2) (2*N) (pack B N A)) y := by
  rw [funext (pack_term s B hn A 2)]
  exact group_hasSum (by decide) hs

theorem signed_descent (hn : 0 < N) (hb : 1 < |B|)
    (h : HasSum (term 1 (B^2) (2*N) (pack B N A)) 0 ∧
      Cert (fun n => (pack (B^2) (2*N) (pack B N A) n:ℂ)) (x:ℂ)) :
    HasSum (term 1 B N A) 0 ∧ Cert (fun n => (pack B N A n:ℂ)) (x:ℂ) := by
  have hb' : 1 < |(B:ℝ)| := by exact_mod_cast hb
  have hg := (Mixed.convergence 1 N B A hb').hasSum
  refine ⟨(grouped hn hg).unique h.1 ▸ hg, h.2.congr ?_⟩
  intro j hj
  have hp : BBP.Mix.Period (pack B N A) (2*N) (B^2) := by
    exact (period_pack hn B A).iterate 2
  exact congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by omega) hp j hj).symm

/-- The test is local to the positive grid attached to the signed block. -/
def LocalInput (N : ℕ) (B : ℚ) : Prop :=
  if 0 < B then AtGrid N B else AtGrid (2*N) (B^2)

theorem local_input (hu : AllGrids) (hn : 0 < N) (hb : 1 < |B|) : LocalInput N B := by
  unfold LocalInput
  split_ifs with h
  · exact hu N B hn (by rwa [abs_of_pos h] at hb)
  · apply hu (2*N) (B^2) (by omega)
    rw [← sq_abs]
    exact one_lt_pow₀ hb (by decide)

theorem local_bridge (h : LocalInput N B) (hn : 0 < N) (hb : 1 < |B|)
    (hx : IsAlgebraic ℚ x) (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    HasSum (term 1 B N A) 0 ∧ Cert (fun n => (pack B N A n:ℂ)) (x:ℂ) := by
  unfold LocalInput at h
  split_ifs at h
  · obtain ⟨g,X,f,hL⟩ := h
    exact g.bridge f hL hx hs
  · obtain ⟨g,X,f,hL⟩ := h
    exact signed_descent hn hb (g.bridge f hL hx (grouped hn hs))

theorem algebraic_of_cubic (hx : x ∈ cubicSpace) : IsAlgebraic ℚ x := by
  have rat (q : ℚ) : IsAlgebraic ℚ (q:ℝ) :=
    ⟨Polynomial.X - Polynomial.C q, (Polynomial.monic_X_sub_C q).ne_zero, by simp⟩
  obtain ⟨a,b,c,rfl⟩ := (coordinates _).mp hx
  exact ((rat a).add ((rat b).mul u_alg)).add ((rat c).mul (u_alg.pow 2))

theorem actual_of_certified (h : Represents x N B) : Numerical x N B := by
  obtain ⟨A,_,hv,_⟩ := both_sums h
  exact ⟨h.1,h.2.1,algebraic_of_cubic (certified_classification h).1,A,hv⟩

theorem certified_of_local (hl : LocalInput N B) (h : Numerical x N B) :
    Represents x N B := by
  obtain ⟨hn,hb,hx,A,hs⟩ := h
  exact ⟨hn,hb,A,local_bridge hl hn hb hx hs⟩

theorem numerical_iff (hu : AllGrids) : Numerical x N B ↔ Represents x N B :=
  ⟨fun h => certified_of_local (local_input hu h.1 h.2.1) h, actual_of_certified⟩

#print axioms signed_descent
#print axioms local_bridge
#print axioms actual_of_certified
#print axioms numerical_iff
end BBP.Period
end

