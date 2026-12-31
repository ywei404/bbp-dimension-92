import Mathlib

/-! # Passing to the complement of a section in a relative exact sequence

The exact sequence is used in degrees 2 and 3. The two outside terms
come from the pair (R,R ∩ T). There the projection is a homotopy
equivalence, hence its pullback is surjective. The proof uses no choice
of a splitting of this sequence.
-/

noncomputable section
namespace BBP.Summand

variable {K : Type} [Field K]
variable {L U V R : Type}
variable [AddCommGroup L] [Module K L] [AddCommGroup U] [Module K U]
variable [AddCommGroup V] [Module K V] [AddCommGroup R] [Module K R]

/-- Pullbacks for a projection and its section, with the contravariant order. -/
structure SectionMaps (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] where
  base : ModuleCat.{0} K
  pull : base →ₗ[K] V
  back : V →ₗ[K] base
  retract : ∀ b, back (pull b) = b

namespace SectionMaps

variable (p : SectionMaps K V)

/-- The action of (s ∘ p)* on cohomology. -/
def act : V →ₗ[K] V := p.pull.comp p.back

theorem idem (v : V) : p.act (p.act v) = p.act v := by
  simp only [act, LinearMap.comp_apply, p.retract]

theorem fixed_of_onto (h : Function.Surjective p.pull) (v : V) : p.act v = v := by
  obtain ⟨b,rfl⟩ := h v
  exact congrArg p.pull (p.retract b)

/-- Complementary projector, landing in the kernel of the section idempotent. -/
def complement : V →ₗ[K] LinearMap.ker p.act :=
  (LinearMap.id - p.act).codRestrict (LinearMap.ker p.act) (by
    intro v
    change p.act (v - p.act v) = 0
    rw [map_sub, p.idem, sub_self])

@[simp] theorem coe_complement (v : V) :
    (p.complement v : V) = v - p.act v := rfl

@[simp] theorem complement_ker (v : LinearMap.ker p.act) :
    p.complement (v : V) = v := by
  apply Subtype.ext
  change (v : V) - p.act v = v
  rw [show p.act v = 0 from v.property, sub_zero]

theorem image_complement :
    LinearMap.range (LinearMap.id - p.act) = LinearMap.ker p.act := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (p.complement x).property
  · intro hv
    exact ⟨v, sub_eq_self.mpr (show p.act v = 0 from hv)⟩

end SectionMaps

/-- Restriction of an intertwiner to the two complementary parts. -/
def induced {p : U →ₗ[K] U} {q : V →ₗ[K] V} (d : U →ₗ[K] V)
    (comm : ∀ x, d (p x) = q (d x)) : LinearMap.ker p →ₗ[K] LinearMap.ker q :=
  (d.comp (LinearMap.ker p).subtype).codRestrict (LinearMap.ker q) (by
    intro x
    change q (d x.val) = 0
    rw [← comm, show p x.val = 0 from x.property, map_zero])

@[simp] theorem induced_apply {p : U →ₗ[K] U} {q : V →ₗ[K] V}
    (d : U →ₗ[K] V) (comm : ∀ x, d (p x) = q (d x)) (x : LinearMap.ker p) :
    (induced d comm x : V) = d x.val := rfl

/-- The forgetful map is invertible on the e-parts even when it is
neither injective nor surjective on the undivided groups. -/
theorem exact_parts (p : SectionMaps K U) (q : SectionMaps K V)
    (a : L →ₗ[K] U) (d : U →ₗ[K] V) (b : V →ₗ[K] R)
    (ex₁ : Function.Exact a d) (ex₂ : Function.Exact d b)
    (left : ∀ l, p.act (a l) = a l)
    (comm : ∀ x, d (p.act x) = q.act (d x))
    (right : ∀ y, b (q.act y) = b y) :
    Function.Bijective (induced d comm) := by
  constructor
  · intro x y h
    have hd : d (x.val - y.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    obtain ⟨l,hl⟩ := (ex₁ _).mp hd
    have hz := left l
    rw [hl, map_sub, show p.act x.val = 0 from x.property,
      show p.act y.val = 0 from y.property, sub_zero] at hz
    exact Subtype.ext (sub_eq_zero.mp hz.symm)
  · intro y
    have hy : q.act y.val = 0 := y.property
    have hb : b y.val = 0 := by rw [← right, hy, map_zero]
    obtain ⟨x,hx⟩ := (ex₂ _).mp hb
    refine ⟨p.complement x, Subtype.ext ?_⟩
    change d (x - p.act x) = y.val
    rw [map_sub, comm, hx, hy, sub_zero]

theorem transport_parts (p : U →ₗ[K] U) (q : V →ₗ[K] V) (d : U →ₗ[K] V)
    (comm : ∀ x, d (p x) = q (d x)) (h : Function.Bijective d) :
    Function.Bijective (induced d comm) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (h.1 (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨x,hx⟩ := h.2 y.val
    have hz : p x = 0 := by
      apply h.1
      rw [comm, hx, map_zero]
      exact y.property
    exact ⟨⟨x,hz⟩, Subtype.ext hx⟩

#print axioms SectionMaps.image_complement
#print axioms exact_parts
#print axioms transport_parts

end BBP.Summand
end

