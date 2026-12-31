import SummandExact

/-! # The cohomology diagram for the smooth pair in Section 23

All groups of one realization can be read over any coefficient field K.
For comparison between realizations the diagram is taken after extension
to a common comparison field. The maps defining the direct summand are
obtained below, rather than supplied as part of the data.
-/

noncomputable section
namespace BBP.Summand

/-- The four successive relative cohomology groups are written in the
order of their long exact sequence. The section maps are pullbacks. -/
structure Diagram (K : Type) [Field K] where
  /-- H²(R,R ∩ T). -/
  left : ModuleCat.{0} K
  /-- H³(Y,T ∪ R). -/
  full : ModuleCat.{0} K
  /-- H³(Y,T). -/
  rel : ModuleCat.{0} K
  /-- H³(R,R ∩ T). -/
  right : ModuleCat.{0} K
  /-- H³(Y°, (T ∪ R) ∩ Y°). -/
  opened : ModuleCat.{0} K
  /-- H²(X,C₀ ∪ E₀)(−1), the tensor product with H¹(Gₘ). -/
  twist : ModuleCat.{0} K
  pLeft : SectionMaps K left
  pFull : SectionMaps K full
  pRel : SectionMaps K rel
  pRight : SectionMaps K right
  pOpen : SectionMaps K opened
  delta : left →ₗ[K] full
  forget : full →ₗ[K] rel
  boundary : rel →ₗ[K] right
  restrict : full →ₗ[K] opened
  /-- Exterior product with the Tate factor. -/
  cup : twist →ₗ[K] opened

variable {K : Type} [Field K]
namespace Diagram
variable (D : Diagram K)

abbrev relAct := D.pRel.act

/-- The degree-three Künneth map for (X,C₀ ∪ E₀) × Gₘ. Its two terms
correspond to degrees zero and one in the second variable. -/
def kunneth : D.pOpen.base × D.twist →ₗ[K] D.opened := D.pOpen.pull.coprod D.cup

@[simp] theorem kunneth_apply (b : D.pOpen.base) (t : D.twist) :
    D.kunneth (b,t) = D.pOpen.pull b + D.cup t := rfl

/-- The long exact sequence of the triple and its naturality under s ∘ p. -/
structure Triple : Prop where
  ex₁ : Function.Exact D.delta D.forget
  ex₂ : Function.Exact D.forget D.boundary
  delta_comm : ∀ l, D.pFull.act (D.delta l) = D.delta (D.pLeft.act l)
  forget_comm : ∀ x, D.forget (D.pFull.act x) = D.relAct (D.forget x)
  boundary_comm : ∀ y, D.boundary (D.relAct y) = D.pRight.act (D.boundary y)
  open_comm : ∀ x, D.restrict (D.pFull.act x) = D.pOpen.act (D.restrict x)

/-- Künneth for the open product and the vanishing of the positive-degree
factor on pullback to the section u = 1. -/
structure Product : Prop where
  kun : Function.Bijective D.kunneth
  section_cup : ∀ t, D.pOpen.back (D.cup t) = 0

structure Laws : Prop extends D.Triple, D.Product

/-- The three conclusions needed from topology, before passage to e-parts. -/
structure Inputs : Prop where
  fix_left : ∀ l, D.pLeft.act l = l
  fix_right : ∀ r, D.pRight.act r = r
  bijective : Function.Bijective D.restrict

variable {D}

/-- The exterior product lands in the e-part, without needing any choice
of inverse for the Künneth map. -/
def cupIn (h : D.Product) : D.twist →ₗ[K] LinearMap.ker D.pOpen.act :=
  D.cup.codRestrict (LinearMap.ker D.pOpen.act) (by
    intro t
    change D.pOpen.pull (D.pOpen.back (D.cup t)) = 0
    rw [h.section_cup, map_zero])

theorem cup_bijective (h : D.Product) : Function.Bijective (cupIn h) := by
  constructor
  · intro t t' he
    have ht : D.cup t = D.cup t' := congrArg Subtype.val he
    have e : D.kunneth (0,t) = D.kunneth (0,t') := by rw [kunneth_apply,kunneth_apply,ht]
    exact congrArg Prod.snd (h.kun.1 e)
  · intro y
    obtain ⟨⟨b,t⟩,he⟩ := h.kun.2 y.val
    have hy : D.pOpen.act y.val = 0 := y.property
    rw [← he,kunneth_apply,map_add] at hy
    change D.pOpen.pull (D.pOpen.back (D.pOpen.pull b)) +
      D.pOpen.pull (D.pOpen.back (D.cup t)) = 0 at hy
    rw [D.pOpen.retract, h.section_cup, map_zero, add_zero] at hy
    rw [kunneth_apply,hy,zero_add] at he
    exact ⟨t,Subtype.ext he⟩

theorem forget_bijective (h : D.Triple) (t : D.Inputs) :
    Function.Bijective (induced D.forget h.forget_comm) := by
  refine exact_parts _ _ D.delta D.forget D.boundary h.ex₁ h.ex₂ ?_ _ ?_
  · intro x
    rw [h.delta_comm,t.fix_left]
  · intro y
    rw [h.boundary_comm,t.fix_right]

theorem open_bijective (h : D.Triple) (t : D.Inputs) :
    Function.Bijective (induced D.restrict h.open_comm) :=
  transport_parts _ _ _ h.open_comm t.bijective

/-- First take the Tate factor of the open pair, then invert restriction,
and finally forget the extra boundary R. -/
def liftIso (h : D.Laws) (t : D.Inputs) :
    D.twist ≃ₗ[K] LinearMap.ker D.pFull.act :=
  (LinearEquiv.ofBijective (cupIn h.toProduct) (cup_bijective h.toProduct)).trans
    (LinearEquiv.ofBijective _ (open_bijective h.toTriple t)).symm

def twistIso (h : D.Laws) (t : D.Inputs) :
    D.twist ≃ₗ[K] LinearMap.ker D.relAct :=
  (liftIso h t).trans (LinearEquiv.ofBijective _ (forget_bijective h.toTriple t))

theorem lift_restrict (h : D.Laws) (t : D.Inputs) (x : D.twist) :
    D.restrict (liftIso h t x) = D.cup x := by
  let e := LinearEquiv.ofBijective _ (open_bijective h.toTriple t)
  exact congrArg Subtype.val (e.apply_symm_apply (cupIn h.toProduct x))

def inclusion (h : D.Laws) (t : D.Inputs) : D.twist →ₗ[K] D.rel :=
  (LinearMap.ker D.relAct).subtype.comp (twistIso h t).toLinearMap

def projection (h : D.Laws) (t : D.Inputs) : D.rel →ₗ[K] D.twist :=
  (twistIso h t).symm.toLinearMap.comp D.pRel.complement

theorem include_lift (h : D.Laws) (t : D.Inputs) (x : D.twist) :
    inclusion h t x = D.forget (liftIso h t x) := rfl

theorem project_include (h : D.Laws) (t : D.Inputs) (x : D.twist) :
    projection h t (inclusion h t x) = x := by
  change (twistIso h t).symm (D.pRel.complement (twistIso h t x)) = x
  rw [SectionMaps.complement_ker, LinearEquiv.symm_apply_apply]

theorem include_project (h : D.Laws) (t : D.Inputs) (y : D.rel) :
    inclusion h t (projection h t y) = y - D.relAct y := by
  change ((twistIso h t) ((twistIso h t).symm (D.pRel.complement y)) : D.rel) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Diagram

/-- A copy of H²(X,C₀ ∪ E₀)(−1) in H³(Y,T), with a retraction and
the exact complementary idempotent explicitly identified. -/
theorem direct_summand (D : Diagram K) (h : D.Laws) (t : D.Inputs) :
    ∃ (i : D.twist →ₗ[K] D.rel) (r : D.rel →ₗ[K] D.twist),
      (∀ x, r (i x) = x) ∧ ∀ y, i (r y) = y - D.relAct y :=
  ⟨Diagram.inclusion h t, Diagram.projection h t, Diagram.project_include h t,
    Diagram.include_project h t⟩

#print axioms Diagram.cup_bijective
#print axioms Diagram.forget_bijective
#print axioms Diagram.open_bijective
#print axioms direct_summand

end BBP.Summand
end

