import SummandDiagram
import GeoData

/-! # Relative cohomology of the cross and of local patches

We use only the listed functorial properties of a relative cohomology
theory. No topological cohomology theory is constructed in this file.
The contractions and charts of the geometric model are actual maps.
-/
noncomputable section
namespace BBP.Summand

open BBP.Geometry Set Filter Topology

structure Pair where
  X : Type
  [space : TopologicalSpace X]
  bd : X → Prop

attribute [instance] Pair.space

structure Arrow (P Q : Pair) where
  f : P.X → Q.X
  cont : Continuous f
  bd : ∀ x, P.bd x → Q.bd (f x)

namespace Arrow
variable {P Q S : Pair}

def ident (P : Pair) : Arrow P P := ⟨id,continuous_id,fun _ h => h⟩

def comp (g : Arrow Q S) (f : Arrow P Q) : Arrow P S :=
  ⟨g.f ∘ f.f,g.cont.comp f.cont,fun x h => g.bd _ (f.bd x h)⟩

@[ext] theorem ext {f g : Arrow P Q} (h : ∀ x, f.f x = g.f x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

end Arrow

/-- Homotopy invariance and vanishing on maps into the boundary are
the topological inputs. The maps act contravariantly. -/
structure Theory (K : Type) [Field K] where
  H : Pair → ℕ → ModuleCat.{0} K
  pull : ∀ {P Q : Pair}, Arrow P Q → ∀ n, H Q n →ₗ[K] H P n
  pull_id : ∀ (P : Pair) (n : ℕ) (x : H P n), pull (.ident P) n x = x
  pull_comp : ∀ {P Q S : Pair} (g : Arrow Q S) (f : Arrow P Q) (n : ℕ) (x : H S n),
    pull (g.comp f) n x = pull f n (pull g n x)
  pull_homotopy : ∀ {P Q : Pair} (f g : Arrow P Q)
    (h : unitInterval × P.X → Q.X), Continuous h →
    (∀ a x, P.bd x → Q.bd (h (a,x))) →
    (∀ x, h (0,x) = f.f x) → (∀ x, h (1,x) = g.f x) →
    ∀ n, pull f n = pull g n
  pull_boundary : ∀ {P Q : Pair} (f : Arrow P Q), (∀ x, Q.bd (f.f x)) →
    ∀ n, pull f n = 0

variable {K : Type} [Field K] {z : ℂ}

def divPair (z : ℂ) : Pair :=
  ⟨C₀ z, fun p => Geometry.f p.val.val.2 = 0⟩

def crossPair (z : ℂ) : Pair :=
  ⟨R z, fun p => T p.val⟩

def crossProj (z : ℂ) : Arrow (crossPair z) (divPair z) where
  f p := ⟨proj p.val,p.property⟩
  cont := by
    change Continuous (fun p : R z => (⟨proj p.val,p.property⟩ : C₀ z))
    unfold proj
    fun_prop
  bd _ h := h

theorem cross_onto (H : Theory K) (h : CrossData z) (n : ℕ) :
    Function.Surjective (H.pull (crossProj z) n) := by
  obtain ⟨⟨e,he⟩,g,hg,h0,h1⟩ := h
  let v : Cross := ⟨(1,0), by simp⟩
  let s : Arrow (divPair z) (crossPair z) := {
    f := fun b => e.symm (b,v)
    cont := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
    bd := by
      intro b hb
      apply ((he (e.symm (b,v))).2.2).mpr
      rw [e.apply_symm_apply]
      exact hb }
  let k : unitInterval × R z → R z :=
    fun q => e.symm ((e q.2).1,g (q.1,(e q.2).2))
  have hk : Continuous k := by
    unfold k
    fun_prop
  have hmap : H.pull (.ident (crossPair z)) n =
      H.pull (s.comp (crossProj z)) n := by
    refine H.pull_homotopy _ _ k hk ?_ ?_ ?_ n
    · intro a x hx
      apply ((he (k (a,x))).2.2).mpr
      simp only [k,e.apply_symm_apply]
      exact ((he x).2.2).mp hx
    · intro x
      change e.symm ((e x).1,g (0,(e x).2)) = x
      rw [h0,Prod.mk.eta]
      exact e.symm_apply_apply x
    · intro x
      change e.symm ((e x).1,g (1,(e x).2)) = e.symm ((crossProj z).f x,v)
      exact congrArg e.symm (Prod.ext (Subtype.ext (he x).1) (Subtype.ext (h1 _)))
  intro y
  refine ⟨H.pull s n y,?_⟩
  rw [← H.pull_comp, ← hmap, H.pull_id]

def patchPair (V : Set (Base z)) (c : Bool) : Pair :=
  ⟨Patch V c, fun p => bdry p.val⟩

def enterPatch (V : Set (Base z)) : Arrow (patchPair V true) (patchPair V false) where
  f p := ⟨p.val,p.property.1,by simp⟩
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal
  bd _ h := h

/-- A pair preserved by a homotopy into its own boundary has zero relative groups. -/
theorem contract_zero (H : Theory K) {V : Set (Base z)} {c : Bool}
    (h : Contracts V c) (n : ℕ) (x : H.H (patchPair V c) n) : x = 0 := by
  obtain ⟨g,hg,h1,h0,hbd⟩ := h
  let r : Arrow (patchPair V c) (patchPair V c) := {
    f := fun p => g (0,p)
    cont := hg.comp (continuous_const.prodMk continuous_id)
    bd := fun p _ => Or.inr (h0 p) }
  have he : H.pull r n = H.pull (.ident (patchPair V c)) n := by
    refine H.pull_homotopy _ _ g hg ?_ (fun _ => rfl) h1 n
    intro a p hp
    rcases hp with hp|hp
    · exact Or.inl ((hbd a p).1.mpr hp)
    · exact Or.inr ((hbd a p).2 hp)
  rw [← H.pull_id (patchPair V c) n x,← he,
    H.pull_boundary r (fun p => Or.inr (h0 p)) n,LinearMap.zero_apply]

/-- Off the divisor the chart inclusion is an isomorphism of pairs. -/
theorem away_bijective (H : Theory K) {V : Set (Base z)}
    (h : ∀ p : Y z, proj p ∈ V → p.val.2.1 ≠ 0) (n : ℕ) :
    Function.Bijective (H.pull (enterPatch V) n) := by
  let i := enterPatch V
  let j : Arrow (patchPair V false) (patchPair V true) := {
    f := fun p => ⟨p.val,p.property.1,fun _ => h p.val p.property.1⟩
    cont := Continuous.subtype_mk continuous_subtypeVal _
    bd := fun _ hp => hp }
  have h₁ : i.comp j = .ident _ := Arrow.ext fun x => Subtype.ext rfl
  have h₂ : j.comp i = .ident _ := Arrow.ext fun x => Subtype.ext rfl
  have hu : Function.LeftInverse (H.pull j n) (H.pull i n) := by
    intro x
    rw [← H.pull_comp, h₁, H.pull_id]
  have hv : Function.RightInverse (H.pull j n) (H.pull i n) := by
    intro x
    rw [← H.pull_comp, h₂, H.pull_id]
  exact ⟨hu.injective,hv.surjective⟩

/-- On a cofinal family of neighborhoods the chart restriction is an
isomorphism in every degree, including on the divisor. -/
theorem cofinal_iso (H : Theory K) (h : LocalData z) (p : Base z) (W : Set (Base z))
    (hw : W ∈ 𝓝 p) (n : ℕ) :
    ∃ V ∈ 𝓝 p, V ⊆ W ∧ Function.Bijective (H.pull (enterPatch V) n) := by
  by_cases hz : Geometry.f p.val.1 = 0
  · obtain ⟨V,hV,hsub,hf,ht⟩ := h.2 p hz W hw
    refine ⟨V,hV,hsub,?_,?_⟩
    · intro x y _
      rw [contract_zero H hf n x,contract_zero H hf n y]
    · intro y
      exact ⟨0,by rw [map_zero,contract_zero H ht n y]⟩
  let U : Set (Base z) := {q | Geometry.f q.val.1 ≠ 0}
  have hu : U ∈ 𝓝 p := by
    have hc : Continuous (fun q : Base z => Geometry.f q.val.1) := by
      unfold Geometry.f
      fun_prop
    exact (isOpen_ne_fun hc continuous_const).mem_nhds hz
  refine ⟨W ∩ U,inter_mem hw hu,Set.inter_subset_left,?_⟩
  exact away_bijective (V:=W ∩ U) H (fun q hq => h.1 q hq.2) n

#print axioms cross_onto
#print axioms contract_zero
#print axioms away_bijective
#print axioms cofinal_iso
end BBP.Summand
end

