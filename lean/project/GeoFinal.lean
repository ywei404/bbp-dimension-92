import GeoDiscs

/-! # Homotopies over the local chart for the two relative pairs -/
noncomputable section
namespace BBP.Geometry
open Set Filter Topology
set_option maxHeartbeats 1100000

variable {z : ℂ}

private def scale (chart : Bool) (a : unitInterval) (c : ℂ × ℂ) : ℂ × ℂ :=
  if chart then (c.1,(a.val:ℂ)^2*c.2) else ((a.val:ℂ)*c.1,(a.val:ℂ)*c.2)

private theorem scale_mul (chart : Bool) (a : unitInterval) (c : ℂ × ℂ) :
    (scale chart a c).1*(scale chart a c).2 = (a.val:ℂ)^2*(c.1*c.2) := by
  cases chart <;> simp [scale] <;> ring

private theorem scale_one (chart : Bool) (c : ℂ × ℂ) :
    scale chart 1 c = c := by cases chart <;> simp [scale]

private theorem norm_mul (a : unitInterval) (x : ℂ) : ‖(a.val:ℂ)^2*x‖ ≤ ‖x‖ := by
  rw [_root_.norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ a.property.1 a.property.2)

theorem contracts (d : Disc z) (chart : Bool) : Contracts d.base chart := by
  let w (q : unitInterval × (Patch d.base chart)) := (q.1.val:ℂ)^2*f (proj q.2.val).val.1
  have hw (q : unitInterval × (Patch d.base chart)) : ‖w q‖ < d.δ :=
    lt_of_le_of_lt (norm_mul q.1 _) q.2.property.1.2.1
  have ht (q : unitInterval × (Patch d.base chart)) : w q ∈ d.e.target := d.ht _ (hw q)
  have hf (q : unitInterval × (Patch d.base chart)) : f (d.e.symm (w q)) = w q := by
    rw [← d.ef,d.e.right_inv (ht q)]
  let F (q : unitInterval × (Patch d.base chart)) : Base z :=
    ⟨(d.e.symm (w q),(proj q.2.val).val.2),d.inside _ _ (hw q) q.2.property.1.2.2⟩
  have hF (q : unitInterval × (Patch d.base chart)) : F q ∈ d.base := by
    refine ⟨d.e.map_target (ht q),?_,q.2.property.1.2.2⟩
    change ‖f (d.e.symm (w q))‖ < d.δ
    rw [hf]
    exact hw q
  let H (q : unitInterval × (Patch d.base chart)) : (Patch d.base chart) :=
    ⟨⟨(F q,scale chart q.1 q.2.val.val.2),by
       change (scale chart q.1 q.2.val.val.2).1*(scale chart q.1 q.2.val.val.2).2 =
         f (d.e.symm (w q))
       rw [scale_mul,q.2.val.property,hf]; rfl⟩,
      hF q,by
        intro hc
        simpa only [scale,hc,ite_true] using q.2.property.2 hc⟩
  have hcw : Continuous w := by unfold w; fun_prop
  have hce : Continuous (fun q => d.e.symm (w q)) :=
    d.e.continuousOn_invFun.comp_continuous hcw ht
  have hcf : Continuous F := by unfold F; fun_prop
  refine ⟨H,?_,?_,?_,?_⟩
  · unfold H
    by_cases h : chart = true
    · simp only [scale,h,ite_true]
      fun_prop
    · simp only [scale,ite_eq_right h]
      fun_prop
  · intro p
    have hx : w (1,p) = f (proj p.val).val.1 := by simp [w]
    have h1 : F (1,p) = proj p.val := by
      apply Subtype.ext
      change (d.e.symm (w (1,p)),(proj p.val).val.2) = (proj p.val).val
      have hl (x : ℂ) (h : x ∈ d.e.source) : d.e.symm (f x) = x := by
        rw [← d.ef,d.e.left_inv h]
      rw [hx,hl _ p.property.1.1]
    apply Subtype.ext
    apply Subtype.ext
    change (F (1,p),scale chart 1 p.val.val.2) = p.val.val
    rw [h1,scale_one]
    rfl
  · intro p
    change f (d.e.symm (w (0,p))) = 0
    rw [hf]
    simp [w]
  · intro a p
    refine ⟨Iff.rfl, ?_⟩
    intro h
    change f (d.e.symm (w (a,p))) = 0
    rw [hf]
    simp [w,h]

theorem local_data (z : ℂ) : LocalData z := by
  constructor
  · intro p hp h
    apply hp
    change f p.val.1.val.1 = 0
    rw [← p.property,h,zero_mul]
  intro p hp W hW
  obtain ⟨d,hd,hsub⟩ := discs p hp W hW
  exact ⟨d.base,hd,hsub,contracts d false,contracts d true⟩

theorem smooth_pair (z : ℂ) : SmoothPairData z :=
  ⟨smooth_both z,section_data z,cross_data z,product_data z,local_data z⟩

#print axioms contracts
#print axioms local_data
#print axioms smooth_pair
end BBP.Geometry
end

