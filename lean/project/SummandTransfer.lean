import SummandStalk

/-! # Comparison of the relative diagrams

Only the comparison isomorphisms on the original groups with their
commutative squares are given. Exactness, the Künneth isomorphism, and
the three conclusions obtained topologically are transported below.
This formulation is over a common coefficient field after extension.
-/

noncomputable section
namespace BBP.Summand
variable {K : Type} [Field K] {D E : Diagram K}

section Linear
variable {A B C A' B' C' : Type}
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [AddCommGroup C] [Module K C]
variable [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
variable [AddCommGroup C'] [Module K C']

theorem carry_exact {f : A →ₗ[K] B} {g : B →ₗ[K] C}
    {f' : A' →ₗ[K] B'} {g' : B' →ₗ[K] C'}
    (a : A ≃ₗ[K] A') (b : B ≃ₗ[K] B') (c : C ≃ₗ[K] C')
    (u : ∀ x, b (f x) = f' (a x)) (v : ∀ y, c (g y) = g' (b y))
    (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y
  obtain ⟨x,rfl⟩ := b.surjective y
  constructor
  · intro hx
    have hz : g x = 0 := c.injective (by rw [v,hx,map_zero])
    obtain ⟨z,rfl⟩ := (h _).mp hz
    exact ⟨a z,(u z).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := a.surjective z
    rw [← hz,← u,← v,h.apply_apply_eq_zero,map_zero]

theorem carry_bijective {f : A →ₗ[K] B} {f' : A' →ₗ[K] B'}
    (a : A ≃ₗ[K] A') (b : B ≃ₗ[K] B')
    (u : ∀ x, b (f x) = f' (a x)) (h : Function.Bijective f) :
    Function.Bijective f' := by
  constructor
  · intro x y hxy
    obtain ⟨x',rfl⟩ := a.surjective x
    obtain ⟨y',rfl⟩ := a.surjective y
    rw [← u,← u] at hxy
    exact congrArg a (h.1 (b.injective hxy))
  · intro y
    obtain ⟨w,rfl⟩ := b.surjective y
    obtain ⟨x,rfl⟩ := h.2 w
    exact ⟨a x,(u x).symm⟩

end Linear

structure Comparison (D E : Diagram K) where
  left : D.left ≃ₗ[K] E.left
  full : D.full ≃ₗ[K] E.full
  rel : D.rel ≃ₗ[K] E.rel
  right : D.right ≃ₗ[K] E.right
  opened : D.opened ≃ₗ[K] E.opened
  base : D.pOpen.base ≃ₗ[K] E.pOpen.base
  twist : D.twist ≃ₗ[K] E.twist
  map_delta : ∀ x, full (D.delta x) = E.delta (left x)
  map_forget : ∀ x, rel (D.forget x) = E.forget (full x)
  map_boundary : ∀ x, right (D.boundary x) = E.boundary (rel x)
  map_restrict : ∀ x, opened (D.restrict x) = E.restrict (full x)
  map_cup : ∀ x, opened (D.cup x) = E.cup (twist x)
  map_left : ∀ x, left (D.pLeft.act x) = E.pLeft.act (left x)
  map_full : ∀ x, full (D.pFull.act x) = E.pFull.act (full x)
  map_rel : ∀ x, rel (D.relAct x) = E.relAct (rel x)
  map_right : ∀ x, right (D.pRight.act x) = E.pRight.act (right x)
  map_pull : ∀ x, opened (D.pOpen.pull x) = E.pOpen.pull (base x)
  map_back : ∀ x, base (D.pOpen.back x) = E.pOpen.back (opened x)

namespace Comparison

variable (c : Comparison D E)

theorem map_open (x : D.opened) :
    c.opened (D.pOpen.act x) = E.pOpen.act (c.opened x) := by
  simp only [SectionMaps.act,LinearMap.comp_apply,c.map_pull,c.map_back]

theorem map_product (x : D.pOpen.base × D.twist) :
    c.opened (D.kunneth x) = E.kunneth ((c.base.prodCongr c.twist) x) := by
  rcases x with ⟨b,t⟩
  change c.opened (D.pOpen.pull b + D.cup t) =
    E.pOpen.pull (c.base b) + E.cup (c.twist t)
  rw [map_add,c.map_pull,c.map_cup]

include c in
theorem laws (h : D.Laws) : E.Laws := by
  refine ⟨⟨carry_exact c.left c.full c.rel c.map_delta c.map_forget h.ex₁,
    carry_exact c.full c.rel c.right c.map_forget c.map_boundary h.ex₂,
    ?_,?_,?_,?_⟩,⟨carry_bijective _ _ c.map_product h.kun,?_⟩⟩
  · intro x
    obtain ⟨y,rfl⟩ := c.left.surjective x
    rw [← c.map_delta,← c.map_full,h.delta_comm,c.map_delta,c.map_left]
  · intro x
    obtain ⟨y,rfl⟩ := c.full.surjective x
    rw [← c.map_full,← c.map_forget,h.forget_comm,c.map_rel,c.map_forget]
  · intro x
    obtain ⟨y,rfl⟩ := c.rel.surjective x
    rw [← c.map_rel,← c.map_boundary,h.boundary_comm,c.map_right,c.map_boundary]
  · intro x
    obtain ⟨y,rfl⟩ := c.full.surjective x
    rw [← c.map_full,← c.map_restrict,h.open_comm,c.map_open,c.map_restrict]
  · intro x
    obtain ⟨y,rfl⟩ := c.twist.surjective x
    rw [← c.map_cup,← c.map_back,h.section_cup,map_zero]

include c in
theorem inputs (t : D.Inputs) : E.Inputs := by
  refine ⟨?_,?_,carry_bijective _ _ c.map_restrict t.bijective⟩
  · intro x
    obtain ⟨y,rfl⟩ := c.left.surjective x
    rw [← c.map_left,t.fix_left]
  · intro x
    obtain ⟨y,rfl⟩ := c.right.surjective x
    rw [← c.map_right,t.fix_right]

open Diagram

theorem natural_inclusion (h : D.Laws) (t : D.Inputs) (x : D.twist) :
    c.rel (inclusion h t x) = inclusion (c.laws h) (c.inputs t) (c.twist x) := by
  rw [include_lift,include_lift,c.map_forget]
  apply congrArg E.forget
  apply (c.inputs t).bijective.1
  rw [← c.map_restrict,lift_restrict,c.map_cup,lift_restrict]

theorem natural_projection (h : D.Laws) (t : D.Inputs) (y : D.rel) :
    c.twist (projection h t y) = projection (c.laws h) (c.inputs t) (c.rel y) := by
  have hinj : Function.Injective (inclusion (c.laws h) (c.inputs t)) :=
    Function.LeftInverse.injective (g := projection (c.laws h) (c.inputs t))
      (project_include _ _)
  apply hinj
  rw [← c.natural_inclusion h t,include_project,include_project,map_sub,c.map_rel]

end Comparison

#print axioms Comparison.laws
#print axioms Comparison.inputs
#print axioms Comparison.natural_inclusion
#print axioms Comparison.natural_projection

end BBP.Summand
end

