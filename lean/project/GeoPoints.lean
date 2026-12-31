import GeoFinal

/-! # The functor of points of the two coordinate rings

This identifies the rings proved smooth with the displayed equations over
arbitrary test algebras, and specializes the descriptions to the analytic
point sets used for the relative pairs. -/
noncomputable section
namespace BBP.Geometry
open MvPolynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {t : Bool} {z : K}

abbrev Solutions (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :=
  {a : Fin 4 → A // a 2*a 3+a 0*(a 0-1)=0 ∧
    (t = true → a 1*(a 1-1)=0) ∧ IsUnit (1-algebraMap K A z*a 0*a 1)}

def realize (F : CoordinateRing t z →ₐ[K] A) : Pol K →ₐ[K] A :=
  (F.comp (Algebra.algHom K (Aff K t) (CoordinateRing t z))).comp (project K t)

private theorem realize_zero (F : CoordinateRing t z →ₐ[K] A)
    {q : Pol K} (hq : q ∈ relations K t) : realize F q = 0 := by
  have h : project K t q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
  simp only [realize,AlgHom.comp_apply,h,map_zero]

def point (F : CoordinateRing t z →ₐ[K] A) : Solutions t z A := by
  refine ⟨fun i => realize F (X i),?_,?_,?_⟩
  · have h : realize F (wall K) = 0 := realize_zero F (Ideal.subset_span (by simp))
    simpa only [wall,map_add,map_mul,map_sub,map_one] using h
  · intro ht
    have h : realize F (edge K t) = 0 := realize_zero F (Ideal.subset_span (by simp))
    simpa only [edge,ht,ite_true,map_mul,map_sub,map_one] using h
  · have h : IsUnit (realize F (1-C z*X 0*X 1)) :=
      (IsLocalization.Away.algebraMap_isUnit (S:=CoordinateRing t z) (away t z)).map F
    rw [map_sub,map_one,map_mul,map_mul,show realize F (C z) = algebraMap K A z by
      exact AlgHom.commutes _ _] at h
    exact h

theorem point_injective : Function.Injective (point (A:=A) (t:=t) (z:=z)) := by
  intro F G h
  have hpoly : realize F = realize G := by
    apply MvPolynomial.algHom_ext
    intro i
    exact congrFun (congrArg Subtype.val h) i
  apply IsLocalization.algHom_ext (Submonoid.powers (away t z))
  apply AlgHom.ext
  intro a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (relations K t) a
  exact DFunLike.congr_fun hpoly q

theorem point_surjective : Function.Surjective (point (A:=A) (t:=t) (z:=z)) := by
  rintro ⟨a,hw,he,hu⟩
  let L : Pol K →ₐ[K] A := aeval a
  have hrel : relations K t ≤ RingHom.ker L.toRingHom := by
    apply Ideal.span_le.mpr
    rintro q (rfl|h)
    · change L (wall K) = 0
      simpa [L,wall] using hw
    rw [Set.mem_singleton_iff] at h
    subst q
    change L (edge K t) = 0
    by_cases ht : t=true
    · simpa [edge,L,ht] using he ht
    simp [edge,L,ht]
  let H : Aff K t →ₐ[K] A := Ideal.Quotient.liftₐ _ L (fun _ h => hrel h)
  have hH : IsUnit (H (away t z)) := by
    change IsUnit (L (1-C z*X 0*X 1))
    simpa [L] using hu
  have hs : ∀ y : Submonoid.powers (away t z), IsUnit (H y) := by
    rintro ⟨y,n,rfl⟩
    simpa using hH.pow n
  refine ⟨IsLocalization.liftAlgHom hs,Subtype.ext ?_⟩
  funext i
  change IsLocalization.lift hs (algebraMap (Aff K t) (CoordinateRing t z)
    (project K t (X i))) = a i
  rw [IsLocalization.lift_eq]
  exact MvPolynomial.aeval_X a i

def points (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :
    (CoordinateRing t z →ₐ[K] A) ≃ Solutions t z A :=
  Equiv.ofBijective point ⟨point_injective,point_surjective⟩

theorem sol_iff (t : Bool) (z : ℂ) (a : Fin 4 → ℂ) :
    (a 2*a 3+a 0*(a 0-1)=0 ∧ (t = true → a 1*(a 1-1)=0) ∧
      IsUnit (1-algebraMap ℂ ℂ z*a 0*a 1)) ↔
    (a 2*a 3 = f (a 0) ∧ (t = true → f (a 1) = 0) ∧ z*a 0*a 1 ≠ 1) := by
  rw [show algebraMap ℂ ℂ z = z by rfl,isUnit_iff_ne_zero,sub_ne_zero,ne_comm]
  have eq (x : ℂ) : x*(x-1) = -f x := by unfold f; ring
  rw [eq,eq,add_neg_eq_zero,neg_eq_zero]

def complex_equiv (t : Bool) (z : ℂ) :
    Solutions t z ℂ ≃ {p : Y z // t = true → T p} where
  toFun p :=
    let h := (sol_iff t z p.val).mp p.property
    ⟨⟨(⟨(p.val 0,p.val 1),h.2.2⟩,p.val 2,p.val 3),h.1⟩,h.2.1⟩
  invFun p := ⟨![p.val.val.1.val.1,p.val.val.1.val.2,p.val.val.2.1,p.val.val.2.2],
    (sol_iff t z _).mpr ⟨p.val.property,p.property,p.val.val.1.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

def complex_points (t : Bool) (z : ℂ) :
    (CoordinateRing t z →ₐ[ℂ] ℂ) ≃ {p : Y z // t = true → T p} :=
  (points t z ℂ).trans (complex_equiv t z)

#print axioms complex_points
#print axioms point_injective
#print axioms point_surjective
end BBP.Geometry
end

