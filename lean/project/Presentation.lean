import Dimension94
import Radices94
import LiftExact

/-!
# The length cut-off presentation in degree one

The target is part of the relation. Exact lifts and inverse lifts preserve
the pair by germ_exact_lift, so closure under the rules of the presentation
is the rational span of its starting pairs. No zero identity is supplied
merely because its value happens to vanish.
-/
noncomputable section
namespace BBP.Formal94
open BBP.Transform BBP.Full BBP.Prime13 BBP.Sevens Real Submodule

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Assertion := Series × ℝ

/-- The evaluation kernel in the ambient space of summable arrays with
algebraic targets. Only genuine finite block combinations are used below. -/
def relations : Submodule ℚ Assertion where
  carrier := {p | IsAlgebraic ℚ p.2 ∧ p.1 ∈ convergent ∧ eval p.1 = p.2 * π}
  zero_mem' := ⟨isAlgebraic_zero, convergent.zero_mem, by simp⟩
  add_mem' := by
    rintro p q ⟨a,b,c⟩ ⟨d,e,f⟩
    refine ⟨a.add d, convergent.add_mem b e, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add, c, f, add_mul]
  smul_mem' := by
    rintro r p ⟨a,b,c⟩
    refine ⟨a.smul r, convergent.smul_mem r b, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, c, smul_mul_assoc]

def shorter (M : ℕ) : Set Assertion :=
  {p | ∃ (c : ℚ) (b : ℕ) (D : ℚ) (L : ℕ) (A : ℕ → ℚ),
    PrimitiveRadix c ∧ 0 < b ∧ 1 < |D| ∧ |D| = c^b ∧ 0 < L ∧ L < M ∧
    p.1 = germ c b D L A ∧ IsAlgebraic ℚ p.2 ∧ HasSum (term 1 D L A) (p.2 * π)}

def generated (M : ℕ) := span ℚ (shorter M)

theorem generated_true (M : ℕ) : generated M ≤ relations := by
  apply span_le.mpr
  rintro p ⟨c,b,D,L,A,_,hb,hD,_,hL,_,e,ha,hs⟩
  have hx : HasSum (fun z => (p.1 z : ℝ)) (p.2 * π) := by
    rw [e]
    exact germ_sum c hb hD hL hs
  exact ⟨ha, hx.summable, eval_sum hx⟩

def presentation (M : ℕ) : Submodule ℚ relations :=
  (generated M).comap relations.subtype

/-- Comparing a generated assertion with the same assertion plus a
zero relation only retains the class of the latter. -/
theorem difference_class {G : Submodule ℚ relations} {F F₀ Z : relations}
    (hf : F = F₀ + Z) (h₀ : F₀ ∈ G) :
    G.mkQ F = G.mkQ Z := by
  rw [hf, map_add, show G.mkQ F₀ = 0 from (Submodule.Quotient.mk_eq_zero G).mpr h₀,
    zero_add]

theorem principal_input {M : ℕ} (i : Fin 92) (hi : len i < M) :
    (mainH i, rows i) ∈ generated M :=
  subset_span ⟨radix i, power i, base i, len i, num i, prim92 i,
    (radix92 i).2.1, big92 i, (radix92 i).2.2, pos92 i, hi, rfl, algebraic92 i, has92 i⟩

/-- The analytic value fixes the target once the formal array is known. -/
theorem mix_generated {M : ℕ} {i j : Fin 92} {a b : ℚ} {f : Series} {x : ℝ}
    (hi : len i < M) (hj : len j < M)
    (hf : f = a • mainH i + b • mainH j)
    (hs : HasSum (fun z => (f z : ℝ)) (x * π)) :
    (f, x) ∈ generated M := by
  let p : Assertion := a • (mainH i, rows i) + b • (mainH j, rows j)
  have hp : p ∈ generated M :=
    (generated M).add_mem ((generated M).smul_mem a (principal_input i hi))
      ((generated M).smul_mem b (principal_input j hj))
  have e : f = p.1 := hf
  have hx : x = p.2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [← eval_sum hs, e]
    exact (generated_true M hp).2.2
  rw [e, hx]
  exact hp

/-- These are the actual assertions, including their irrational targets. -/
def lastSix : Fin 6 → Assertion :=
  ![(starH 6, (2 : ℝ)^(1/7 : ℝ) * √7),
    (starH 7, (2 : ℝ)^(2/7 : ℝ) * √7),
    (starH 8, (2 : ℝ)^(3/7 : ℝ) * √7),
    (starH 9, (2 : ℝ)^(4/7 : ℝ) * √7),
    (starH 10, (2 : ℝ)^(5/7 : ℝ) * √7),
    (starH 11, (2 : ℝ)^(6/7 : ℝ) * √7)]

theorem six_generated (i : Fin 6) : lastSix i ∈ generated 840 := by
  fin_cases i
  · change (starH 6, (2 : ℝ)^(1/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 43) (j := 58) (by decide +kernel) (by decide +kernel)
      before99 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r99)
  · change (starH 7, (2 : ℝ)^(2/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 45) (j := 59) (by decide +kernel) (by decide +kernel)
      before100 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r100)
  · change (starH 8, (2 : ℝ)^(3/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 47) (j := 60) (by decide +kernel) (by decide +kernel)
      before101 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r101)
  · change (starH 9, (2 : ℝ)^(4/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 49) (j := 61) (by decide +kernel) (by decide +kernel)
      before102 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r102)
  · change (starH 10, (2 : ℝ)^(5/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 51) (j := 62) (by decide +kernel) (by decide +kernel)
      before103 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r103)
  · change (starH 11, (2 : ℝ)^(6/7 : ℝ) * √7) ∈ generated 840
    exact mix_generated (i := 53) (j := 63) (by decide +kernel) (by decide +kernel)
      before104 (germ_sum 2 (b := 60) (by decide) (by norm_num) (by decide) r104)

def seventhRelation (i : Fin 6) : relations :=
  ⟨lastSix i, generated_true 840 (six_generated i)⟩

/-- Each starred seventh-angle assertion has zero class modulo the shorter
inputs, even though its coefficient vector admits no single proper lift. -/
theorem six_zero_classes (i : Fin 6) :
    (presentation 840).mkQ (seventhRelation i) = 0 :=
  (Submodule.Quotient.mk_eq_zero (presentation 840)).mpr (six_generated i)

#print axioms generated_true
#print axioms difference_class
#print axioms principal_input
#print axioms mix_generated
#print axioms six_generated
#print axioms six_zero_classes

end BBP.Formal94
end
