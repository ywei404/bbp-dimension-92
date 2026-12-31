import SummandTheory

/-! # Local verification of the relative restriction map

A germ has a representative on a neighborhood. It is zero precisely
when that representative vanishes on a smaller neighborhood. We prove
injectivity and surjectivity using these elementary direct-limit laws.
The local-to-global theorem for a quasi-isomorphism of derived direct
images is separated out as an input.
-/
noncomputable section
namespace BBP.Summand
open BBP.Geometry Set Filter Topology

variable {K : Type} [Field K] {z : ℂ} {c : Bool} {n : ℕ}
variable {V W U : Set (Base z)}

def shrink (c : Bool) (h : V ⊆ W) : Arrow (patchPair V c) (patchPair W c) where
  f p := ⟨p.val,h p.property.1,p.property.2⟩
  cont := Continuous.subtype_mk continuous_subtypeVal _
  bd _ h := h

/-- Stalk of the n-th relative direct image. -/
structure Stalk (H : Theory K) (p : Base z) (n : ℕ) (c : Bool) where
  space : ModuleCat.{0} K
  germ : ∀ V ∈ 𝓝 p, H.H (patchPair V c) n →ₗ[K] space
  represent : ∀ x : space, ∃ V, ∃ hV : V ∈ 𝓝 p, ∃ y, germ V hV y = x
  shrink_germ : ∀ {V W} (hV : V ∈ 𝓝 p) (hW : W ∈ 𝓝 p) (h : V ⊆ W) (x),
    germ V hV (H.pull (shrink c h) n x) = germ W hW x
  eventually_zero : ∀ {W} (hW : W ∈ 𝓝 p) (x), germ W hW x = 0 →
    ∃ V ∈ 𝓝 p, ∃ h : V ⊆ W, H.pull (shrink c h) n x = 0

/-- The morphism induced by restricting to u ≠ 0. -/
structure StalkMap (H : Theory K) (p : Base z) (n : ℕ) where
  source : Stalk H p n false
  target : Stalk H p n true
  map : source.space →ₗ[K] target.space
  natural : ∀ {W} (hW : W ∈ 𝓝 p) (x),
    map (source.germ W hW x) = target.germ W hW (H.pull (enterPatch W) n x)

theorem shrink_natural (H : Theory K) (n : ℕ) (h : V ⊆ W)
    (x : H.H (patchPair W false) n) :
    H.pull (enterPatch V) n (H.pull (shrink false h) n x) =
      H.pull (shrink true h) n (H.pull (enterPatch W) n x) := by
  rw [← H.pull_comp,← H.pull_comp]
  have he : (shrink false h).comp (enterPatch V) =
      (enterPatch W).comp (shrink true h) := Arrow.ext fun _ => Subtype.ext rfl
  rw [he]

theorem stalk_bijective {H : Theory K} (h : LocalData z) {p : Base z}
    (S : StalkMap H p n) : Function.Bijective S.map := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    obtain ⟨W,hW,x,rfl⟩ := S.source.represent y
    rw [S.natural] at hy
    obtain ⟨U,hU,hu,hzero⟩ := S.target.eventually_zero hW _ hy
    obtain ⟨V,hV,hv,hiso⟩ := cofinal_iso H h p U hU n
    have he : H.pull (shrink false (hv.trans hu)) n x = 0 := by
      apply hiso.1
      rw [map_zero,shrink_natural]
      have hf : shrink true (hv.trans hu) = (shrink true hu).comp (shrink true hv) :=
        Arrow.ext fun _ => Subtype.ext rfl
      rw [hf,H.pull_comp,hzero,map_zero]
    rw [← S.source.shrink_germ hV hW (hv.trans hu),he,map_zero]
  · intro y
    obtain ⟨W,hW,x,rfl⟩ := S.target.represent y
    obtain ⟨V,hV,hv,hiso⟩ := cofinal_iso H h p W hW n
    obtain ⟨v,he⟩ := hiso.2 (H.pull (shrink true hv) n x)
    exact ⟨S.source.germ V hV v, by rw [S.natural,he,S.target.shrink_germ hV hW hv]⟩

/-- A relative direct-image description of restriction. Detection is
the standard passage from isomorphisms on all cohomology stalks to an
isomorphism on relative hypercohomology in degree three. -/
structure DirectImages (H : Theory K) (z : ℂ) (D : Diagram K) where
  stalks : ∀ (p : Base z) (n : ℕ), StalkMap H p n
  detect : (∀ p n, Function.Bijective (stalks p n).map) → Function.Bijective D.restrict

theorem relative_restriction {H : Theory K} {D : Diagram K} (S : DirectImages H z D)
    (h : LocalData z) : Function.Bijective D.restrict :=
  S.detect (fun p n => stalk_bijective h (S.stalks p n))

/-- Identifies a boundary group and its projection with the relative
cohomology of the cross over C₀. -/
structure BoundaryIdentification (H : Theory K) (z : ℂ) (n : ℕ)
    {V : Type} [AddCommGroup V] [Module K V] (s : SectionMaps K V) where
  onCross : H.H (crossPair z) n ≃ₗ[K] V
  onDivisor : H.H (divPair z) n ≃ₗ[K] s.base
  commute : ∀ x, onCross (H.pull (crossProj z) n x) = s.pull (onDivisor x)

theorem fixed_boundary {H : Theory K} {V : Type} [AddCommGroup V] [Module K V]
    {s : SectionMaps K V} (h : BoundaryIdentification H z n s) (g : CrossData z) :
    ∀ v, s.act v = v := by
  apply s.fixed_of_onto
  intro v
  obtain ⟨x,rfl⟩ := h.onCross.surjective v
  obtain ⟨b,rfl⟩ := cross_onto H g n x
  exact ⟨h.onDivisor b,(h.commute b).symm⟩

/-- Standard cohomological inputs at fixed z. The cross and the local
restriction conclusions are proved from the explicit homotopies. -/
structure Betti (H : Theory K) (z : ℂ) (D : Diagram K) where
  left : BoundaryIdentification H z 2 D.pLeft
  right : BoundaryIdentification H z 3 D.pRight
  directImages : DirectImages H z D
  triple : SectionData z → D.Triple
  product : ProductData z → D.Product

namespace Betti
variable {H : Theory K} {D : Diagram K}

theorem inputs (h : Betti H z D) (g : SmoothPairData z) : D.Inputs :=
  ⟨fixed_boundary h.left g.cross, fixed_boundary h.right g.cross,
    relative_restriction h.directImages g.local_retraction⟩

theorem laws (h : Betti H z D) (g : SmoothPairData z) : D.Laws :=
  ⟨h.triple g.section_map,h.product g.product⟩

theorem smooth_split (h : Betti H z D) (g : SmoothPairData z) :
    ∃ (i : D.twist →ₗ[K] D.rel) (r : D.rel →ₗ[K] D.twist),
      (∀ x, r (i x) = x) ∧ ∀ y, i (r y) = y - D.relAct y :=
  direct_summand D (h.laws g) (h.inputs g)

end Betti

#print axioms stalk_bijective
#print axioms relative_restriction
#print axioms fixed_boundary
#print axioms Betti.smooth_split
end BBP.Summand
end

