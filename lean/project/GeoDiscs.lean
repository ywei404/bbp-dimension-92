import GeoProducts

/-! # Local coordinates along the crossing divisor -/
noncomputable section
namespace BBP.Geometry
open Set Filter Topology Metric
set_option maxHeartbeats 950000

variable {z : ℂ}

theorem local_inverse (x : ℂ) (hx : f x = 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = f ∧ x ∈ e.source := by
  have hc : HasStrictDerivAt f (1*(1-x)+x*(0-1)) x :=
    (hasStrictDerivAt_id x).mul ((hasStrictDerivAt_const x (1:ℂ)).sub (hasStrictDerivAt_id x))
  have hn : 1*(1-x)+x*(0-1) ≠ 0 := by
    rcases mul_eq_zero.mp hx with h|h
    · simp [h]
    · rw [← sub_eq_zero.mp h]
      norm_num
  have H := hc.hasStrictFDerivAt_equiv hn
  exact ⟨H.toOpenPartialHomeomorph f,rfl,H.mem_toOpenPartialHomeomorph_source⟩

/-- The disc in f-coordinates is centered at zero, the other at c. -/
structure Disc (z : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  ef : (e : ℂ → ℂ) = f
  c : ℂ
  δ : ℝ
  ε : ℝ
  hδ : 0 < δ
  hε : 0 < ε
  ht : ∀ x : ℂ, ‖x‖ < δ → x ∈ e.target
  inside : ∀ x y : ℂ, ‖x‖ < δ → dist y c < ε → z * e.symm x * y ≠ 1

def Disc.base (d : Disc z) : Set (Base z) :=
  {q | q.val.1 ∈ d.e.source ∧ ‖f q.val.1‖ < d.δ ∧ dist q.val.2 d.c < d.ε}

theorem Disc.isOpen_base (d : Disc z) : IsOpen d.base := by
  exact (d.e.open_source.preimage (by fun_prop : Continuous fun p : Base z => p.val.1)).inter
    ((isOpen_lt (by fun_prop : Continuous fun p : Base z => ‖f p.val.1‖)
    (continuous_const (y:=d.δ))).inter (isOpen_lt (by fun_prop : Continuous fun p : Base z => dist p.val.2 d.c)
    (continuous_const (y:=d.ε))))

theorem discs (p : Base z) (hp : f p.val.1 = 0) (W : Set (Base z)) (hw : W ∈ 𝓝 p) :
    ∃ d : Disc z, d.base ∈ 𝓝 p ∧ d.base ⊆ W := by
  obtain ⟨e,he,hs⟩ := local_inverse _ hp
  have hz : (0:ℂ) ∈ e.target := by
    have h := e.map_source hs
    rwa [he,hp] at h
  have hz' : e.symm 0 = p.val.1 := by
    have h := e.left_inv hs
    rwa [he,hp] at h
  obtain ⟨O,hO,hOW⟩ := (mem_nhds_subtype {q : ℂ × ℂ | z*q.1*q.2 ≠ 1} p W).mp hw
  have hB : {q : ℂ × ℂ | z*q.1*q.2 ≠ 1} ∈ 𝓝 p.val := by
    exact (isOpen_ne_fun (by fun_prop : Continuous fun q : ℂ × ℂ => z*q.1*q.2)
      continuous_const).mem_nhds p.property
  let g : ℂ × ℂ → ℂ × ℂ := fun q => (e.symm q.1,q.2)
  have hc : ContinuousAt g (0,p.val.2) :=
    by
      have h : ContinuousAt e.symm ((0,p.val.2) : ℂ × ℂ).1 := e.symm.continuousAt hz
      exact (h.comp (continuousAt_fst : ContinuousAt Prod.fst ((0,p.val.2) : ℂ × ℂ))).prodMk_nhds
        continuousAt_snd
  have hn : g ⁻¹' (O ∩ {q : ℂ × ℂ | z*q.1*q.2 ≠ 1}) ∈ 𝓝 (0,p.val.2) := by
    apply hc.preimage_mem_nhds
    rw [show g (0,p.val.2) = p.val by simp [g,hz']]
    exact inter_mem hO hB
  obtain ⟨U,hu,V,hv,hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (e.open_target.mem_nhds hz))
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hv
  have hh {x : ℂ} (hx : ‖x‖ < δ) : x ∈ U ∩ e.target :=
    hδ' (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  let d : Disc z := ⟨e,he,p.val.2,δ,ε,hδ,hε,fun _ h => (hh h).2,
    fun x y hx hy => (hUV (a:=(x,y)) ⟨(hh hx).1,hε' (Metric.mem_ball.mpr hy)⟩).2⟩
  refine ⟨d,d.isOpen_base.mem_nhds ?_,?_⟩
  · exact ⟨hs,by change ‖f p.val.1‖ < δ; rwa [hp,norm_zero],
      by change dist p.val.2 p.val.2 < ε; rwa [dist_self]⟩
  · intro q hq
    have h := (hUV (a:=(f q.val.1,q.val.2)) ⟨(hh hq.2.1).1,hε' (Metric.mem_ball.mpr hq.2.2)⟩).1
    have eq : g (f q.val.1,q.val.2) = q.val := by
      change (e.symm (f q.val.1),q.val.2) = q.val
      rw [← he,e.left_inv hq.1]
    exact hOW (show q.val ∈ O from eq ▸ (show g (f q.val.1,q.val.2) ∈ O from h))

#print axioms local_inverse
#print axioms discs
end BBP.Geometry
end

