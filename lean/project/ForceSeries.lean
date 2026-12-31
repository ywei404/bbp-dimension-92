import ForceFactor

/-! # From the sum itself to divisibility

The real sum enters this argument through the previously verified
logarithmic filter and Baker's theorem. No coordinate identities need to
be assumed for this version of the proposition. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 BBP.Transform BBP.Coordinates Polynomial
set_option maxHeartbeats 1500000

variable {p N d ν L : ℕ} {B : ℚ} {f H : ℚ[X]} {z t : ℂ} {A : ℕ → ℚ} {x : ℝ}

/-- Coefficient polynomial with the manuscript's one-based indexing. -/
def numerator (N : ℕ) (A : ℕ → ℚ) : ℚ[X] :=
  ∑ r ∈ Finset.Icc 1 N, C (A r) * X^r

theorem weight_numerator (y : ℂ) :
    weight N (numerator N A) y = rawWeight N A y := by
  rw [weight,numerator,map_sum,Finset.sum_div,← Finset.sum_neg_distrib,rawWeight]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul,aeval_C,map_pow,aeval_X]
  simp only [Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,show algebraMap ℚ ℂ (A r) = (A r : ℂ) by simp]
  ring

theorem products_of_sum (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) (hx : IsAlgebraic ℚ (x:ℂ))
    (hs : HasSum (term 1 B N A) (x * Real.pi)) :
    Products (fun j : Fin N => weight N (numerator N A) (node t z j))
             (fun j => 1 - node t z j) := by
  simp only [weight_numerator]
  let g (j : Fin N) := rawWeight N A (node t z j)
  let w := (x:ℂ) / Complex.I
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have hw : IsAlgebraic ℚ w := by
    rw [show w = (x:ℂ) * Complex.I⁻¹ from div_eq_mul_inv _ _]
    exact hx.mul hi.inv
  have he : ((x * Real.pi : ℝ) : ℂ) = w * (Real.pi * Complex.I) := by
    rw [Complex.ofReal_mul]
    unfold w
    field_simp [Complex.I_ne_zero]
  rw [← Complex.hasSum_ofReal] at hs
  refine ⟨Module.Dual ℚ ℂ,fun F i => F (g i),?_,?_⟩
  · intro i
    exact (Module.forall_dual_apply_eq_zero_iff ℚ (g i)).mp
  intro F
  let δ (j : Fin N) := 1 - node t z j
  have hδ (j : Fin N) : δ j ≠ 0 := delta_ne_zero hN hB hz ht j
  have h : (∑ j, (F (g j) : ℂ) * Complex.log (δ j)) = (F w : ℂ)*(Real.pi*Complex.I) :=
    filter_transport baker_verified hN hB hz ht hw (((raw_hasSum hN hB hz ht A).unique hs).trans he)
      ((Algebra.linearMap ℚ ℂ).comp F)
  let u : Option (Fin N) → ℚ := fun i => i.elim (F w) (fun j => F (g j))
  obtain ⟨D,hD,E,hE⟩ := clearIntegers u
  have hc (i : Option (Fin N)) : (E i : ℂ) = D * (u i : ℂ) := by
    exact_mod_cast hE i
  have he' : (∑ j, (E (some j):ℂ)*Complex.log (δ j)) = (E none:ℂ)*(Real.pi*Complex.I) := by
    simp only [hc,u,Option.elim,mul_assoc,← Finset.mul_sum,h]
  refine ⟨D,fun j => E (some j), E none,hD,fun j => hE (some j),?_⟩
  calc
    _ = ∏ j, Complex.exp ((E (some j):ℂ)*Complex.log (δ j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_intCast_mul,Complex.exp_log (hδ j)]
    _ = _ := by rw [← Complex.exp_sum,he',Complex.exp_intCast_mul,Complex.exp_pi_mul_I]

/-- The conclusion for a signed rational BBP series with algebraic multiplier. -/
theorem forced_factors_of_sum (hN : 0 < N) (hB : 1 < |B|) (hNL : N = d*L)
    (hA : numerator N A = X^ν * H.comp (X^d)) (hm : f.Monic) (hi : Irreducible f)
    (hdiv : f ∣ X^L - C B)
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hpB : ¬ p ∣ B.num.natAbs)
    (hpD : ¬ p ∣ B.den) (hp1 : p ∣ (f.eval 1).num.natAbs)
    (hx : IsAlgebraic ℚ (x:ℂ)) (hs : HasSum (term 1 B N A) (x * Real.pi)) :
    f ∣ H := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hN
  have hz := Complex.isPrimitiveRoot_exp N hN.ne'
  exact forced_factors hN hB hNL hA hm hi hdiv hp hpN hpB hpD hp1 hz ht
    (products_of_sum hN hB hz ht hx hs)

#print axioms weight_numerator
#print axioms products_of_sum
#print axioms forced_factors_of_sum

end BBP.Forced
end
