import SpectrumCoord

/-! # Rational coordinates on a finite spectrum

For the coordinate test of §20 the domain is the rational span of all
the weights and the target multiplier. A functional on this span extends
to the whole ambient vector space. Conversely, a complex-valued linear
map on the span is recovered by a finite linear combination of its
rational basis coordinates. Only the declared positive-index spectrum
is needed, and repeated frequencies are allowed. -/
noncomputable section
namespace BBP.Second
open Finset
set_option maxHeartbeats 660000
set_option maxRecDepth 4500

variable {ι : Type} [Fintype ι] {f : ℕ → ℂ} {x : ℂ}

/-- The exact rational domain in the definition of (C). -/
def weightSpan (w : ι → ℂ) (x : ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (insert x (Set.range w))

instance finite_weightSpan (w : ι → ℂ) (x : ℂ) : Module.Finite ℚ (weightSpan w x) :=
  Module.Finite.span_of_finite ℚ ((Set.finite_range w).insert x)

def weightIn (w : ι → ℂ) (x : ℂ) (i : ι) : weightSpan w x :=
  ⟨w i,Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

def targetIn (w : ι → ℂ) (x : ℂ) : weightSpan w x :=
  ⟨x,Submodule.subset_span (Set.mem_insert _ _)⟩

/-- The frequencies remain fixed under each rational coordinate map. -/
def CoordinateQ (a w : ι → ℂ) (x : ℂ) : Prop :=
  ∀ G : weightSpan w x →ₗ[ℚ] ℚ,
    HasSum (fun n : ℕ => (∑ i, (G (weightIn w x i):ℂ) * a i^n) / (n:ℂ)^2)
      ((G (targetIn w x):ℂ) * (Real.pi:ℂ)^2)

theorem Cert.iff_globalQ (a w : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → f n = ∑ i, w i*a i^n) :
    Cert f x ↔ ∀ G : ℂ →ₗ[ℚ] ℚ,
      HasSum (fun n : ℕ => (∑ i, (G (w i):ℂ) * a i^n) / (n:ℂ)^2)
        ((G x:ℂ) * (Real.pi:ℂ)^2) := by
  constructor
  · intro h G
    exact h.test a w he ((Algebra.linearMap ℚ ℂ).comp G)
  intro h
  let S := weightSpan w x
  obtain ⟨R,hR⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let b := Module.finBasis ℚ S
  let W : ι → S := weightIn w x
  let X : S := targetIn w x
  refine ⟨ι,inferInstance,a,w,he,?_⟩
  intro F
  let G (j : Fin (Module.finrank ℚ S)) := (b.coord j).comp R
  have expand (t : S) : F t = ∑ j, (G j t:ℂ) * F (b j) := by
    have e := congrArg (F.comp S.subtype) (b.sum_repr t)
    have hrt : R t = t := LinearMap.congr_fun hR t
    simp only [G,LinearMap.comp_apply,hrt]
    simp only [map_sum,map_smul,Algebra.smul_def] at e
    exact e.symm
  have H := hasSum_sum (s:=univ) (fun j _ => (h (G j)).mul_right (F (b j)))
  have hu : (∑ j, ((G j x:ℂ) * (Real.pi:ℂ)^2) * F (b j)) = F x * (Real.pi:ℂ)^2 := by
    conv_rhs => rw [show F x = _ from expand X,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    change (G j x:ℂ) * (Real.pi:ℂ)^2 * F (b j) =
      (G j x:ℂ) * F (b j) * (Real.pi:ℂ)^2
    ring
  rw [hu] at H
  refine H.congr_fun ?_
  intro n
  symm
  simp only [div_mul_eq_mul_div,←Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [show F (w i) = _ from expand (W i),Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  change (G j (w i):ℂ) * a i^n * F (b j) = (G j (w i):ℂ) * F (b j) * a i^n
  ring

theorem Cert.iff_coordinates (a w : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → f n = ∑ i, w i*a i^n) :
    Cert f x ↔ CoordinateQ a w x := by
  rw [Cert.iff_globalQ a w he]
  constructor
  · intro h G
    let S := weightSpan w x
    obtain ⟨R,hR⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    have hw (i : ι) : R (w i) = weightIn w x i := LinearMap.congr_fun hR (weightIn w x i)
    have hx : R x = targetIn w x := LinearMap.congr_fun hR (targetIn w x)
    simpa only [LinearMap.comp_apply,hw,hx] using h (G.comp R)
  · intro h G
    exact h (G.comp (weightSpan w x).subtype)

#print axioms Cert.iff_coordinates
#print axioms Cert.iff_globalQ
end BBP.Second
end
