import GeoPoints

/-! # Products as algebraic maps of pairs

The descriptions of the open chart, the cross over the divisor, and the
section are functorial over arbitrary test algebras. The Boolean parameter
selects either the ambient variety or the boundary. -/
noncomputable section
namespace BBP.Geometry.Relative
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {z : K} {t : Bool}

abbrev X (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :=
  {p : A × A // (t = true → p.2*(p.2-1) = 0) ∧ IsUnit (1-algebraMap K A z*p.1*p.2)}
abbrev U (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :=
  {a : Solutions t z A // IsUnit (a.val 2)}
abbrev R (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :=
  {a : Solutions t z A // a.val 0*(a.val 0-1)=0}
abbrev D (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :=
  {p : X t z A // p.val.1*(p.val.1-1)=0}
abbrev Axes (A : Type) [CommRing A] := {p : A × A // p.1*p.2=0}

def toBase (a : Solutions t z A) : X t z A :=
  ⟨(a.val 0,a.val 1),a.property.2⟩

def sectionMap (p : X t z A) : Solutions t z A :=
  ⟨![p.val.1,p.val.2,1,-(p.val.1*(p.val.1-1))],
    by simp,p.property⟩

theorem section_right : Function.RightInverse (sectionMap (t:=t) (z:=z) (A:=A)) toBase :=
  fun _ => rfl

def chart (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :
    U t z A ≃ (X t z A × Aˣ) where
  toFun p := (toBase p.val,p.property.unit)
  invFun q := ⟨⟨![q.1.val.1,q.1.val.2,q.2,
      -(q.2⁻¹:Aˣ).val*(q.1.val.1*(q.1.val.1-1))],by simp [← mul_assoc],q.1.property⟩,
      q.2.isUnit⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · have h : p.val.val 0 * (p.val.val 0 - 1) = -(p.val.val 2 * p.val.val 3) :=
        eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans p.val.property.1)
      change -((p.property.unit⁻¹ : Aˣ):A)*(p.val.val 0*(p.val.val 0-1)) = p.val.val 3
      rw [h,neg_mul_neg,← mul_assoc,show ((p.property.unit⁻¹:Aˣ):A)*p.val.val 2 = 1 from
        Units.inv_mul p.property.unit,one_mul]
  right_inv q := by
    exact Prod.ext rfl (Units.ext rfl)

def cross (t : Bool) (z : K) (A : Type) [CommRing A] [Algebra K A] :
    R t z A ≃ (D t z A × Axes A) where
  toFun p := (⟨toBase p.val,p.property⟩,⟨(p.val.val 2,p.val.val 3),by
    simpa only [p.property,add_zero] using p.val.property.1⟩)
  invFun q := ⟨⟨![q.1.val.val.1,q.1.val.val.2,q.2.val.1,q.2.val.2], by
    change q.2.val.1*q.2.val.2 + q.1.val.val.1*(q.1.val.val.1-1)=0
    rw [q.2.property,q.1.property,add_zero],q.1.val.property⟩,q.1.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

variable (φ : A →ₐ[K] B)
def baseChange (p : X t z A) : X t z B :=
  ⟨(φ p.val.1,φ p.val.2),fun h => by simpa using congrArg φ (p.property.1 h),
    by simpa using p.property.2.map φ⟩

def push (a : Solutions t z A) : Solutions t z B :=
  ⟨φ ∘ a.val, by simpa using congrArg φ a.property.1,(baseChange φ (toBase a)).property⟩

theorem push_point (F : CoordinateRing t z →ₐ[K] A) :
    push φ (point F) = point (φ.comp F) := rfl

theorem push_section (p : X t z A) :
    push φ (sectionMap p) = sectionMap (baseChange φ p) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [push,sectionMap,baseChange]

theorem push_chart (p : U t z A) :
    chart t z B ⟨push φ p.val,p.property.map φ⟩ =
      (baseChange φ (chart t z A p).1,Units.map φ.toMonoidHom (chart t z A p).2) :=
  Prod.ext rfl (Units.ext rfl)

theorem push_cross (p : R t z A) :
    cross t z B ⟨push φ p.val,by simpa [push] using congrArg φ p.property⟩ =
      (⟨baseChange φ (cross t z A p).1.val,by
        simpa [baseChange] using congrArg φ (cross t z A p).1.property⟩,
        ⟨(φ (cross t z A p).2.val.1,φ (cross t z A p).2.val.2),by
          simpa using congrArg φ (cross t z A p).2.property⟩) := rfl

#print axioms section_right
#print axioms push_point
#print axioms push_section
#print axioms push_cross
#print axioms push_chart
end BBP.Geometry.Relative
end

