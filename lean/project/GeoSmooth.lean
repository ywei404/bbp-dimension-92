import Mathlib

/-! # Smoothness of the two affine schemes in §23

The two equations are lifted simultaneously across an arbitrary square-zero
ideal by an explicit first-order correction. The omitted hyperbola is handled
by localization, so the conclusion is algebraic smoothness over the base ring.
-/
noncomputable section
namespace BBP.Geometry
open MvPolynomial
set_option maxHeartbeats 800000

/-- The four variables in order are x, y, u, v. -/
abbrev Pol (K : Type) [CommRing K] := MvPolynomial (Fin 4) K

variable (K : Type) [CommRing K]
def wall : Pol K := X 2 * X 3 + X 0 * (X 0 - 1)
def edge (t : Bool) : Pol K := if t then X 1 * (X 1 - 1) else 0
def relations (t : Bool) : Ideal (Pol K) := Ideal.span {wall K, edge K t}
abbrev Aff (t : Bool) := Pol K ⧸ relations K t
abbrev project (t : Bool) := Ideal.Quotient.mkₐ K (relations K t)

private theorem wall_zero (t : Bool) : project K t (wall K) = 0 := by
  change Ideal.Quotient.mk _ _ = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem edge_zero (t : Bool) : project K t (edge K t) = 0 := by
  change Ideal.Quotient.mk _ _ = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem sq_zero {B : Type} [CommRing B] (I : Ideal B) (hi : I ^ 2 = ⊥) {x : B}
    (h : x ∈ I) : x^2 = 0 := by
  have h2 : x^2 ∈ I^2 := Ideal.pow_mem_pow h 2
  rwa [hi,Ideal.mem_bot] at h2

private theorem correct {B : Type} [CommRing B] (x u v : B) (w : B)
    (e : w = u*v+x*(x-1)) (h : w^2 = 0) :
    (u-4*u*w)*v+(x-(2*x-1)*w)*(x-(2*x-1)*w-1) = 0 := by
  calc
    _ = ((2*x-1)^2-4)*w^2 := by rw [e]; ring
    _ = _ := by rw [h,mul_zero]

theorem aff_smooth (t : Bool) : Algebra.Smooth K (Aff K t) where
  finitePresentation := Algebra.FinitePresentation.quotient
    (Submodule.fg_span (by simp : ({wall K,edge K t} : Set (Pol K)).Finite))
  formallySmooth := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hi F
    let π := Ideal.Quotient.mkₐ K I
    choose a ha using fun i : Fin 4 => Ideal.Quotient.mkₐ_surjective K I
      (F (project K t (X i)))
    let w := a 2 * a 3 + a 0 * (a 0 - 1)
    let e := if t then a 1 * (a 1 - 1) else 0
    have hw : π w = 0 := by
      have h := congrArg F (wall_zero K t)
      simp only [π,w,wall,map_add,map_mul,map_sub,map_one,ha,map_zero] at *
      exact h
    have he : π e = 0 := by
      have h := congrArg F (edge_zero K t)
      simp only [π,e,edge,apply_ite π,apply_ite (project K t),apply_ite F,map_mul,
        map_sub,map_one,ha,map_zero] at *
      exact h
    have hw2 := sq_zero I hi (Ideal.Quotient.eq_zero_iff_mem.mp hw)
    have he2 := sq_zero I hi (Ideal.Quotient.eq_zero_iff_mem.mp he)
    let L : Pol K →ₐ[K] B := aeval ![
      a 0-(2*a 0-1)*w,a 1-(2*a 1-1)*e,a 2-4*a 2*w,a 3]
    have lwall : L (wall K) = 0 := by
      simp [wall,L]
      exact correct _ _ _ w rfl hw2
    have ledge : L (edge K t) = 0 := by
      by_cases ht : t = true
      · have h := correct (a 1) 0 0 e (by simp [e,ht]) he2
        simpa [edge,L,ht] using h
      simp [edge,ht]
    have hrel : relations K t ≤ RingHom.ker L.toRingHom := by
      apply Ideal.span_le.mpr
      rintro f (rfl|h)
      · exact lwall
      rw [Set.mem_singleton_iff] at h
      subst f
      exact ledge
    let G : Aff K t →ₐ[K] B := Ideal.Quotient.liftₐ _ L (fun _ h => hrel h)
    have hcomp : π.comp L = F.comp (project K t) := by
      apply MvPolynomial.algHom_ext
      intro i
      change π (L (X i)) = _
      have hmap (j : Fin 4) : π (a j) = F (project K t (X j)) := ha j
      fin_cases i <;> simp [L,hw,he,hmap]
    refine ⟨G, ?_⟩
    apply AlgHom.ext
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (relations K t) y
    exact DFunLike.congr_fun hcomp f

variable {K}
def away (t : Bool) (z : K) : Aff K t := project K t (1 - C z * X 0 * X 1)
abbrev CoordinateRing (t : Bool) (z : K) := Localization.Away (away t z)

theorem smooth (t : Bool) (z : K) : Algebra.Smooth K (CoordinateRing t z) := by
  let _ := aff_smooth K t
  let _ : Algebra.Smooth (Aff K t) (CoordinateRing t z) :=
    Algebra.Smooth.of_isLocalization_Away (away t z)
  exact Algebra.Smooth.comp K (Aff K t) (CoordinateRing t z)

theorem smooth_both (z : K) :
    Algebra.Smooth K (CoordinateRing false z) ∧ Algebra.Smooth K (CoordinateRing true z) :=
  ⟨smooth false z, smooth true z⟩

/-- Pointwise independence of the gradients of uv+x(x-1) and y(y-1). -/
theorem jacobian {x y u v a b : K} (huv : u*v=x*(1-x)) (he : y*(1-y)=0)
    (hx : a*(2*x-1)=0) (hy : b*(2*y-1)=0) (hu : a*v=0) : a=0 ∧ b=0 := by
  constructor
  · linear_combination (2*x-1)*hx + 4*u*hu - 4*a*huv
  · linear_combination (2*y-1)*hy + 4*b*he

#print axioms jacobian
#print axioms aff_smooth
#print axioms smooth_both
end BBP.Geometry
end

