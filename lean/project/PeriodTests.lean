import PeriodBridge
import PeriodFilter

/-! Section 22. The bridge holds for each fixed Fourier grid and its
original coefficients, without replacing the given representation. -/
noncomputable section
namespace BBP.Period
open BBP.Second BBP.Prime13 BBP.Transform BBP.Evaluations
open scoped ComplexConjugate
set_option maxHeartbeats 900000

structure GridData (N : ℕ) (B : ℚ) where
  hn : 0 < N
  hb : 1 < |B|
  z : ℂ
  r : ℂ
  root : IsPrimitiveRoot z N
  power : r^N = (B:ℂ)⁻¹

namespace GridData
variable {N : ℕ} {B : ℚ} {A : ℕ → ℚ} {x : ℝ} {X : Type} (g : GridData N B)

def node := nodes N g.r g.z
def ell (j : Fin N) := -Complex.log (1 - g.node j)
def dilog (j : Fin N) := li2 (g.node j)
def logNode (j : Fin N) := Complex.log (g.node j)
abbrev Model (g : GridData N B) (X : Type) := Frame X g.ell g.dilog g.logNode

theorem radius_lt : ‖g.r‖ < 1 := by
  simpa using (grid_inside g.hn g.hb g.root g.power).2 0
theorem radius_pos : 0 < ‖g.r‖ := norm_pos_iff.mpr (grid_inside g.hn g.hb g.root g.power).1
theorem norm_node (j : Fin N) : ‖g.node j‖ = ‖g.r‖ := by
  have hu := Complex.norm_eq_one_of_pow_eq_one g.root.pow_eq_one g.hn.ne'
  simp [node,nodes,norm_pow,hu]
theorem regular (j : Fin N) : g.node j ≠ 0 ∧ g.node j ≠ 1 := by
  have h := g.norm_node j
  constructor
  · intro e
    rw [e,norm_zero] at h
    exact g.radius_pos.ne h
  intro e
  rw [e,norm_one] at h
  exact g.radius_lt.ne h.symm

theorem radial (j : Fin N) :
    -g.logNode j - conj (g.logNode j) = (-2:ℂ) * (Real.log ‖g.r‖:ℂ) := by
  apply Complex.ext <;> simp [logNode,Complex.log_re,g.norm_node]
  ring

theorem radial_ne : (-2:ℂ) * (Real.log ‖g.r‖:ℂ) ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  exact_mod_cast (Real.log_neg g.radius_pos g.radius_lt).ne

theorem vanishing (f : g.Model X) (hL : f.L) (hx : IsAlgebraic ℚ x)
    (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    f.Vanishes (weights N A g.r g.z) (x:ℂ) :=
  f.vanishes hL (weight_alg g.hn g.root g.power A)
    (hx.isIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ)).isAlgebraic
    (numerical g.hn g.hb g.root g.power hs)

theorem test_Z_vanishing (f : g.Model X) (hv : f.Vanishes (weights N A g.r g.z) (x:ℂ)) :
    HasSum (term 1 B N A) 0 := by
  have he := f.logarithmic_part hv g.radial_ne g.radial
  have h := logarithmic g.hn g.hb g.root g.power A
  change HasSum _ (∑ j, weights N A g.r g.z j * g.ell j) at h
  rw [he] at h
  rw [← Complex.hasSum_ofReal,Complex.ofReal_zero]
  exact h

theorem test_C_vanishing (f : g.Model X) (hv : f.Vanishes (weights N A g.r g.z) (x:ℂ)) :
    dilogTest g.node (weights N A g.r g.z) (x:ℂ) := by
  let W := weights N A g.r g.z
  let S := weightSpan W (x:ℂ)
  obtain ⟨R,hR⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  intro G
  let F := (Algebra.linearMap ℚ ℂ).comp (G.comp R)
  have he (v : S) : F v = (G v:ℂ) := by
    have hv : R v = v := LinearMap.congr_fun hR v
    simp [F,hv]
  have hw (j : Fin N) : F (W j) = (G (weightIn W (x:ℂ) j):ℂ) := he (weightIn W (x:ℂ) j)
  have ht : F (x:ℂ) = (G (targetIn W (x:ℂ)):ℂ) := he (targetIn W (x:ℂ))
  have h := f.coordinate_part hv F
  change (∑ j, F (W j) * g.dilog j) = F (x:ℂ) * (Real.pi:ℂ)^2 at h
  simp only [hw,ht] at h
  exact h

theorem test_Z (f : g.Model X) (hL : f.L) (hx : IsAlgebraic ℚ x)
    (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    HasSum (term 1 B N A) 0 := g.test_Z_vanishing f (g.vanishing f hL hx hs)

theorem test_C (f : g.Model X) (hL : f.L) (hx : IsAlgebraic ℚ x)
    (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    dilogTest g.node (weights N A g.r g.z) (x:ℂ) := g.test_C_vanishing f (g.vanishing f hL hx hs)

theorem bridge (f : g.Model X) (hL : f.L) (hx : IsAlgebraic ℚ x)
    (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    HasSum (term 1 B N A) 0 ∧ Cert (fun n => (pack B N A n:ℂ)) (x:ℂ) :=
  ⟨g.test_Z f hL hx hs,
    (fourier_test g.hn g.hb g.root g.power).mpr (g.test_C f hL hx hs)⟩

/-- A failed test exposes the very linear combination in the kernel.
No inference is made by differentiating an equality at one point. -/
theorem obstruction (f : g.Model X) (hx : IsAlgebraic ℚ x)
    (hs : HasSum (term 2 B N A) (x*Real.pi^2))
    (hbad : ¬ (HasSum (term 1 B N A) 0 ∧ dilogTest g.node (weights N A g.r g.z) (x:ℂ))) :
    let Φ := fun Q => (∑ j, weights N A g.r g.z j * corner f.M j Q) +
      ((x:ℂ)/4) * f.t Q ^ 2
    Φ f.P = 0 ∧ (∃ Q, Φ Q ≠ 0) ∧ ¬f.L := by
  have hv : ¬f.Vanishes (weights N A g.r g.z) (x:ℂ) := by
    intro he
    exact hbad ⟨g.test_Z_vanishing f he,g.test_C_vanishing f he⟩
  refine ⟨?_, not_forall.mp hv,fun hL => hv (g.vanishing f hL hx hs)⟩
  have h := numerical g.hn g.hb g.root g.power hs
  simp only [f.corner_at,dilog,node,f.tate,tau_sq,h]
  ring

#print axioms obstruction
#print axioms radial
#print axioms test_Z
#print axioms test_C
#print axioms bridge
end GridData
end BBP.Period
end

