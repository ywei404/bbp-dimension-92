import ForceGrid

/-! # The forced-factor proposition of Section 6

The polynomial H may have arbitrary degree and ν may be any natural number.
The statement in the manuscript follows by restriction. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 Polynomial
set_option maxHeartbeats 1000000

variable {p N d ν L : ℕ} {B : ℚ} {f H A : ℚ[X]} {z t : ℂ}

def weight (N : ℕ) (A : ℚ[X]) (x : ℂ) : ℂ := -(aeval x⁻¹ A / (N : ℂ))

/-- A prime away from N and both parts of B can detect a divisor of H
through the coordinate products alone. The numerator tests on signed
rationals are stated with the absolute value of the integer numerator. -/
theorem forced_factors (hN : 0 < N) (hB : 1 < |B|) (hNL : N = d*L)
    (hA : A = X^ν * H.comp (X^d)) (hm : f.Monic) (hi : Irreducible f)
    (hdiv : f ∣ X^L - C B)
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hpB : ¬ p ∣ B.num.natAbs)
    (hpD : ¬ p ∣ B.den) (hp1 : p ∣ (f.eval 1).num.natAbs)
    (hz : IsPrimitiveRoot z N) (ht : t^N = (B:ℂ)⁻¹)
    (hc : Products (fun j : Fin N => weight N A (node t z j))
                   (fun j => 1 - node t z j)) : f ∣ H := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [hNL,e,zero_mul] at hN; omega)
  have hb : B ≠ 1 := by intro e; rw [e,abs_one] at hB; exact lt_irrefl _ hB
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := place_exists p
  have hvN : v.v N = 0 := by
    rw [hv _ hN.ne',Nat.factorization_eq_zero_of_not_dvd hpN,Nat.cast_zero]
  have hvB : v.v (B:ℂ) = 0 := by
    rw [of_rat hv (Rat.cast_ne_zero.mp (base_ne_zero hB)),
      Nat.factorization_eq_zero_of_not_dvd hpB,Nat.factorization_eq_zero_of_not_dvd hpD,sub_self]
  obtain ⟨a,ha,hpow,hpos⟩ := pullback_root hd hm hdiv hb hp hv hp1
  rw [← hNL] at hpow
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,zero_pow hN.ne'] at hpow
    exact base_ne_zero hB hpow.symm
  obtain ⟨i,hx,hactive,hrest⟩ := isolate hN hB hz ht hvN hvB hpow hpos
  have he := hc.vanish (delta_ne_zero hN hB hz ht) hactive hrest
  change weight N A (node t z i) = 0 at he
  rw [weight,hx,inv_inv,hA,map_mul,map_pow,aeval_X,aeval_comp,map_pow,aeval_X,
    neg_eq_zero] at he
  have hz0 := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have hh := (mul_eq_zero.mp hz0).resolve_left (pow_ne_zero _ ha0)
  rw [minpoly.eq_of_irreducible_of_monic hi ha hm]
  exact minpoly.dvd ℚ (a^d) hh

/-- The product identities in a family of rational coordinates imply
the predicate used in the proposition. This includes a basis expansion
in any given number field, viewed in ℂ. -/
theorem products_of_coordinates {w δ : Fin N → ℂ}
    {I : Type} [Fintype I] (b : I → ℂ) (q : I → Fin N → ℚ)
    (hw : ∀ j, w j = ∑ k, (q k j : ℂ) * b k)
    (he : ∀ k, ∃ (D : ℕ) (E : Fin N → ℤ) (m : ℤ), 0 < D ∧
      (∀ j, (E j : ℚ) = D * q k j) ∧ (∏ j, δ j ^ E j) = (-1:ℂ)^m) :
    Products w δ := by
  refine ⟨I,q,?_,he⟩
  intro i hi
  simp [hw i,hi]

#print axioms forced_factors
#print axioms products_of_coordinates

end BBP.Forced
end
