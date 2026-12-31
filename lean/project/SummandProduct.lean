import SummandRelative

/-! # Restricting the exterior product to the unit section

The Gₘ coordinate of the section factors through a point. We deduce
the vanishing of the entire degree-one term by tensor induction.
-/
noncomputable section
namespace BBP.Summand.Model
open BBP.Geometry
open scoped TensorProduct

variable {K : Type} [Field K] {H : Theory K} {z : ℂ}

def pointPair : Pair := ⟨Unit,fun _ => False⟩

/-- This projection forgets the boundary, so its source has empty boundary. -/
def absPair (P : Pair) : Pair := ⟨P.X,fun _ => False⟩

def absMap {P Q : Pair} (g : Arrow P Q) : Arrow (absPair P) (absPair Q) :=
  ⟨g.f,g.cont,fun _ h => h.elim⟩

def coord (z : ℂ) : Arrow (absPair (openPair z)) torus where
  f x := ⟨x.val.val.2.1,x.property⟩
  cont := by
    change Continuous (fun x : Chart z => (⟨x.val.val.2.1,x.property⟩ : Star))
    fun_prop
  bd _ h := h.elim

def toPoint (z : ℂ) : Arrow (absPair (basePair z true)) pointPair :=
  ⟨fun _ => (),continuous_const,fun _ h => h.elim⟩

def one : Arrow pointPair torus :=
  ⟨fun _ => ⟨1,one_ne_zero⟩,continuous_const,fun _ h => h.elim⟩

/-- Künneth for the open product, naturality of the exterior product,
and the positive-degree cohomology of a point. -/
structure Products (op : Operations H z) where
  kun : ProductData z → Function.Bijective (diagram op).kunneth
  cupBase : H.H (basePair z true) 2 →ₗ[K]
    H.H (absPair (basePair z true)) 1 →ₗ[K] H.H (basePair z true) 3
  natural : ∀ (g : Arrow (basePair z true) (openPair z)) (a b),
    H.pull g 3 (op.cup (a ⊗ₜ[K] b)) =
      cupBase (H.pull ((pO z).comp g) 2 a) (H.pull ((coord z).comp (absMap g)) 1 b)
  point_zero : ∀ x : H.H pointPair 1, x = 0

variable {op : Operations H z}

theorem unit_zero (h : Products op) (b : H.H torus 1) :
    H.pull ((coord z).comp (absMap (sO z))) 1 b = 0 := by
  have e : (coord z).comp (absMap (sO z)) = one.comp (toPoint z) :=
    Arrow.ext fun _ => rfl
  rw [e,H.pull_comp,h.point_zero (H.pull one 1 b),map_zero]

theorem section_zero (h : Products op) (t : Twist H z) :
    H.pull (sO z) 3 (op.cup t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [h.natural,unit_zero h,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

theorem product_law (h : Products op) (g : ProductData z) : (diagram op).Product :=
  ⟨h.kun g, section_zero h⟩

/-- The Betti data are constructed from the geometric arrows. -/
def realization (e : LongExact op) (h : Products op) (imgs : DirectImages H z (diagram op)) :
    Betti H z (diagram op) :=
  betti op e (product_law h) imgs

theorem smooth_pair_summand (e : LongExact op) (h : Products op)
    (imgs : DirectImages H z (diagram op)) :
    ∃ (i : Twist H z →ₗ[K] H.H (totalPair z false) 3)
      (r : H.H (totalPair z false) 3 →ₗ[K] Twist H z),
      (∀ x, r (i x) = x) ∧
      ∀ y, i (r y) = y - H.pull ((sY z false).comp (pY z false)) 3 y :=
  relative_pair op e (product_law h) imgs

#print axioms unit_zero
#print axioms section_zero
#print axioms smooth_pair_summand
end BBP.Summand.Model
end

