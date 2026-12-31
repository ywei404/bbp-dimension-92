import GeoData

/-! # Products of complex point pairs and contraction of the cross -/
noncomputable section
namespace BBP.Geometry
set_option maxHeartbeats 900000

@[fun_prop] theorem f_cont : Continuous f := by unfold f; fun_prop
@[fun_prop] theorem proj_cont {z : ℂ} : Continuous (proj (z:=z)) := by unfold proj; fun_prop

theorem section_data (z : ℂ) : SectionData z := by
  let s : Base z → Y z := fun p => ⟨(p,1,f p.val.1),one_mul _⟩
  exact ⟨s,by unfold s; fun_prop, fun _ => rfl, fun _ => rfl⟩

def cross_equiv (z : ℂ) : R z ≃ₜ (C₀ z × Cross) where
  toFun p := (⟨proj p.val,p.property⟩,⟨p.val.val.2,p.val.property.trans p.property⟩)
  invFun p := ⟨⟨(p.1.val,p.2.val),p.2.property.trans p.1.property.symm⟩,p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def chart_equiv (z : ℂ) : Chart z ≃ₜ (Base z × Star) where
  toFun p := (proj p.val,⟨p.val.val.2.1,p.property⟩)
  invFun p := ⟨⟨(p.1,p.2.val,f p.1.val.1 / p.2.val),mul_div_cancel₀ _ p.2.property⟩,
    p.2.property⟩
  left_inv p := by
    have he := p.val.property
    change p.val.val.2.1 * p.val.val.2.2 = f (proj p.val).val.1 at he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (by
      change f (proj p.val).val.1 / p.val.val.2.1 = p.val.val.2.2
      rw [← he, mul_div_cancel_left₀ _ p.property]))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop (disch:=intro q; exact q.2.property)

theorem product_data (z : ℂ) : ProductData z :=
  ⟨chart_equiv z,fun _ => ⟨rfl,rfl,Iff.rfl⟩⟩

/-- First contract the cross onto its origin, then slide along the first
axis to the section point. -/
private def r (a : unitInterval) : ℂ := (max 0 (1-2*a.val) : ℝ)
private def s (a : unitInterval) : ℂ := (max 0 (2*a.val-1) : ℝ)

private theorem sr (a : unitInterval) : s a * r a = 0 := by
  rcases le_total (2*a.val) 1 with h|h
  · simp [s,max_eq_left (show 2*a.val-1 ≤ 0 by linarith)]
  · simp [r,max_eq_left (show 1-2*a.val ≤ 0 by linarith)]

def contract_cross (p : unitInterval × Cross) : Cross :=
  ⟨(r p.1*p.2.val.1+s p.1,r p.1*p.2.val.2),by
    change (r p.1*p.2.val.1+s p.1)*(r p.1*p.2.val.2) = 0
    rw [show (r p.1*p.2.val.1+s p.1)*(r p.1*p.2.val.2) =
        r p.1^2*(p.2.val.1*p.2.val.2)+(s p.1*r p.1)*p.2.val.2 by ring,
      p.2.property,sr,mul_zero,zero_mul,add_zero]⟩

theorem cross_data (z : ℂ) : CrossData z := by
  refine ⟨⟨cross_equiv z,fun _ => ⟨rfl,rfl,Iff.rfl⟩⟩,contract_cross,?_,?_,?_⟩
  · unfold contract_cross r s
    fun_prop
  · intro p
    apply Subtype.ext
    norm_num [contract_cross,r,s]
  · intro p
    norm_num [contract_cross,r,s]

#print axioms section_data
#print axioms product_data
#print axioms cross_data
end BBP.Geometry
end

