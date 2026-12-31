import SummandFiltration

/-! # The actual relative pairs and their arrows

This file constructs the diagram from a relative theory. The three
geometric maps of the long exact sequence and chart restriction are
implemented using their underlying continuous maps of pairs. Only the
connecting morphism and the exterior product require additional data.
-/
noncomputable section
namespace BBP.Summand.Model
open BBP.Geometry

variable {K : Type} [Field K] {z : ℂ}

def basePair (z : ℂ) (extra : Bool) : Pair :=
  ⟨Base z,fun p => f p.val.2 = 0 ∨ extra = true ∧ f p.val.1 = 0⟩

def totalPair (z : ℂ) (extra : Bool) : Pair :=
  ⟨Y z,fun p => T p ∨ extra = true ∧ f (proj p).val.1 = 0⟩

def openPair (z : ℂ) : Pair := ⟨Chart z,fun p => bdry p.val⟩
def torus : Pair := ⟨Star,fun _ => False⟩

def s (p : Base z) : Y z := ⟨(p,1,Geometry.f p.val.1),one_mul _⟩

@[fun_prop] theorem cont_s : Continuous (s (z:=z)) := by
  unfold s Geometry.f
  fun_prop

def pY (z : ℂ) (t : Bool) : Arrow (totalPair z t) (basePair z t) where
  f := proj
  cont := by
    change Continuous (proj (z:=z))
    unfold proj
    fun_prop
  bd _ h := h

def sY (z : ℂ) (t : Bool) : Arrow (basePair z t) (totalPair z t) :=
  ⟨s,cont_s,fun _ h => h⟩

def sR (z : ℂ) : Arrow (divPair z) (crossPair z) where
  f b := ⟨s b.val,b.property⟩
  cont := Continuous.subtype_mk (cont_s.comp continuous_subtypeVal) _
  bd _ h := h

def pO (z : ℂ) : Arrow (openPair z) (basePair z true) where
  f p := proj p.val
  cont := by
    change Continuous (fun p : Chart z => proj p.val)
    unfold proj
    fun_prop
  bd := by
    intro p h
    exact h.imp_right (fun e => ⟨rfl,e⟩)

def sO (z : ℂ) : Arrow (basePair z true) (openPair z) where
  f p := ⟨s p,one_ne_zero⟩
  cont := Continuous.subtype_mk cont_s _
  bd _ h := h.imp_right And.right

def forgetR (z : ℂ) : Arrow (totalPair z false) (totalPair z true) :=
  ⟨id,continuous_id,fun _ h => h.imp_right (fun e => ⟨rfl,e.2⟩)⟩

def boundary (z : ℂ) : Arrow (crossPair z) (totalPair z false) :=
  ⟨Subtype.val,continuous_subtypeVal,fun _ h => Or.inl h⟩

def chart (z : ℂ) : Arrow (openPair z) (totalPair z true) :=
  ⟨Subtype.val,continuous_subtypeVal,fun _ h => h.imp_right (fun e => ⟨rfl,e⟩)⟩

variable (H : Theory K)

def sectionMaps {P Q : Pair} (p : Arrow P Q) (u : Arrow Q P)
    (h : ∀ x, p.f (u.f x) = x) (n : ℕ) : SectionMaps K (H.H P n) where
  base := H.H Q n
  pull := H.pull p n
  back := H.pull u n
  retract x := by
    have hp : p.comp u = Arrow.ident Q := Arrow.ext h
    rw [← H.pull_comp,hp,H.pull_id]

/-- The Tate twist as the actual degree-one tensor factor. -/
abbrev Twist (z : ℂ) :=
  TensorProduct K (H.H (basePair z true) 2) (H.H torus 1)

/-- The connecting arrow of the triple and exterior product with H¹(Gₘ). -/
structure Operations (z : ℂ) where
  delta : H.H (crossPair z) 2 →ₗ[K] H.H (totalPair z true) 3
  cup : Twist H z →ₗ[K] H.H (openPair z) 3

variable {H}

def diagram (op : Operations H z) : Diagram K where
  left := H.H (crossPair z) 2
  full := H.H (totalPair z true) 3
  rel := H.H (totalPair z false) 3
  right := H.H (crossPair z) 3
  opened := H.H (openPair z) 3
  twist := ModuleCat.of K (Twist H z)
  pLeft := sectionMaps H (crossProj z) (sR z) (fun _ => rfl) 2
  pFull := sectionMaps H (pY z true) (sY z true) (fun _ => rfl) 3
  pRel := sectionMaps H (pY z false) (sY z false) (fun _ => rfl) 3
  pRight := sectionMaps H (crossProj z) (sR z) (fun _ => rfl) 3
  pOpen := sectionMaps H (pO z) (sO z) (fun _ => rfl) 3
  delta := op.delta
  forget := H.pull (forgetR z) 3
  boundary := H.pull (boundary z) 3
  restrict := H.pull (chart z) 3
  cup := op.cup

/-- The section action, now expressed as the actual pullback. -/
theorem action {P Q : Pair} (p : Arrow P Q) (u : Arrow Q P)
    (h : ∀ x, p.f (u.f x) = x) (n : ℕ) (x : H.H P n) :
    (sectionMaps H p u h n).act x = H.pull (u.comp p) n x :=
  (H.pull_comp u p n x).symm

theorem square {P Q A B : Pair} (p : Arrow P A) (u : Arrow A P)
    (q : Arrow Q B) (v : Arrow B Q) (j : Arrow P Q)
    (hp : ∀ x, p.f (u.f x) = x) (hq : ∀ x, q.f (v.f x) = x)
    (comm : ∀ x, v.f (q.f (j.f x)) = j.f (u.f (p.f x)))
    (n : ℕ) (x : H.H Q n) :
    H.pull j n ((sectionMaps H q v hq n).act x) =
      (sectionMaps H p u hp n).act (H.pull j n x) := by
  have e : (v.comp q).comp j = j.comp (u.comp p) := Arrow.ext comm
  rw [action,action,← H.pull_comp,← H.pull_comp,e]

/-- The long exact sequence and naturality of the connecting map.
The remaining squares follow from functoriality of maps of pairs. -/
structure LongExact (op : Operations H z) : Prop where
  before : Function.Exact op.delta (H.pull (forgetR z) 3)
  after : Function.Exact (H.pull (forgetR z) 3) (H.pull (boundary z) 3)
  natural : ∀ x,
    H.pull ((sY z true).comp (pY z true)) 3 (op.delta x) =
      op.delta (H.pull ((sR z).comp (crossProj z)) 2 x)

variable (op : Operations H z)

theorem triple (h : LongExact op) : (diagram op).Triple where
  ex₁ := h.before
  ex₂ := h.after
  delta_comm x :=
    (H.pull_comp (sY z true) (pY z true) 3 (op.delta x)).symm.trans
      ((h.natural x).trans (congrArg op.delta (H.pull_comp (sR z) (crossProj z) 2 x)))
  forget_comm x := square (pY z false) (sY z false) (pY z true) (sY z true)
    (forgetR z) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 3 x
  boundary_comm x := square (crossProj z) (sR z) (pY z false) (sY z false)
    (boundary z) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 3 x
  open_comm x := square (pO z) (sO z) (pY z true) (sY z true)
    (chart z) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 3 x

def betti (h : LongExact op) (p : ProductData z → (diagram op).Product)
    (imgs : DirectImages H z (diagram op)) : Betti H z (diagram op) where
  left := ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _,fun _ => rfl⟩
  right := ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _,fun _ => rfl⟩
  directImages := imgs
  triple _ := triple op h
  product := p

theorem relative_pair (h : LongExact op) (p : ProductData z → (diagram op).Product)
    (imgs : DirectImages H z (diagram op)) :
    ∃ (i : Twist H z →ₗ[K] H.H (totalPair z false) 3)
      (r : H.H (totalPair z false) 3 →ₗ[K] Twist H z),
      (∀ x, r (i x) = x) ∧
      ∀ y, i (r y) = y - H.pull ((sY z false).comp (pY z false)) 3 y := by
  obtain ⟨i,r,h1,h2⟩ := (betti op h p imgs).smooth_split (smooth_pair z)
  refine ⟨i,r,h1,fun y => ?_⟩
  rw [← action (pY z false) (sY z false) (fun _ => rfl)]
  exact h2 y

#print axioms triple
#print axioms relative_pair
end BBP.Summand.Model
end

