import ForceTwist

/-! # Exact omission of the other residues

The trigonometric factor may be any real algebraic number fixed by every
automorphism fixing the roots of unity. The projection keeps A(j) itself
at j congruent to 2a modulo d. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 BBP.Transform BBP.Coordinates Polynomial
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {d p a : ℕ} {c : ℚ} {u T : ℝ} {A : ℕ → ℚ}

theorem selected_shape (hd : 0 < d) (A : ℕ → ℚ) (a : ℕ) :
    numerator (d*24) (filterResidue d (2*a) A) =
      X^(offset d a) * (compressed d (filterResidue d (2*a) A)).comp (X^d) := by
  apply residue_shape
  intro j hj hj0
  have he : j%d = 2*a%d := by
    by_contra h
    exact hj0 (by simp [filterResidue,h])
  have hm : (2*a+(d-1))%d = (j-1)%d := by
    rw [← Nat.mod_add_mod, ← he, Nat.mod_add_mod,show j+(d-1)=j-1+d by omega,
      Nat.add_mod_right]
  have hn := Nat.mod_add_div (j-1) d
  unfold offset
  omega

theorem projection_components (r : ℕ) (hd : d.Prime) (hc : 1 < c) (hp : p.Prime)
    (hc1 : c.num.natAbs.factorization p = 1) (hc2 : ¬ p ∣ c.den)
    (hu : u^(2*d) = (c:ℝ)) (hT : CyclotomicCoefficient (T:ℂ))
    (hs : HasSum (term 1 (c^12) (d*24) A) (u^(2*a) * T * Real.pi)) :
    HasSum (term 1 (c^12) (d*24) (filterResidue d r A))
      (if 2*a % d = r % d then u^(2*a) * T * Real.pi else 0) := by
  classical
  have h2 : 0 < 2*d := Nat.mul_pos (by decide) hd.pos
  have hN : 0 < d*24 := Nat.mul_pos hd.pos (by decide)
  have hB : 1 < |c^12| := (one_lt_pow₀ hc (by decide : 12 ≠ 0)).trans_le (le_abs_self _)
  have h0 : u ≠ 0 := by
    intro e
    rw [e,zero_pow h2.ne'] at hu
    exact (by exact_mod_cast (show c ≠ 0 by linarith) : (c:ℝ) ≠ 0) hu.symm
  have hu0 : (u:ℂ) ≠ 0 := by exact_mod_cast h0
  have hue : (u:ℂ)^(2*d) = (c:ℂ) := by exact_mod_cast hu
  have hpw (n : ℕ) : ((u:ℂ)^n)^(2*d) = ((c^n:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm n,pow_mul,hue,Rat.cast_pow]
  obtain ⟨τ,hfix,hτ⟩ := some_twist hd hc hp hc1 hc2 h0 hu
  let N := d*24
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  let t := (u:ℂ)⁻¹
  let y := (u:ℂ)^(2*a)
  let w := (T:ℂ)/Complex.I
  let yr := (u:ℂ)^r
  let F := ratioAvg τ yr (2*d)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  have ht : t^N = ((c^12:ℚ):ℂ)⁻¹ := by
    unfold t N
    rw [inv_pow,show d*24 = 2*d*12 by ring,pow_mul,hue,Rat.cast_pow]
  have hy : y ≠ 0 := pow_ne_zero _ hu0
  have hr : yr ≠ 0 := pow_ne_zero _ hu0
  have hw : τ w = w := by
    rw [show w = (T:ℂ)/Complex.I by rfl, map_div₀, hT.2 τ hfix,
      hfix 4 Complex.I (by decide) Complex.I_pow_four]
  have hwa : IsAlgebraic ℚ (w*y) := by
    have hi : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow (by decide : 0 < 4)
      (by rw [Complex.I_pow_four];exact isAlgebraic_one)
    unfold w
    rw [div_eq_mul_inv]
    exact (hT.1.mul hi.inv).mul (rad_alg h2 (hpw (2*a)))
  have hv : ((u^(2*a) * T * Real.pi : ℝ) : ℂ) = (w*y)*(Real.pi*Complex.I) := by
    push_cast
    unfold w y
    field_simp [Complex.I_ne_zero]
  have proj : F (w*y)*(Real.pi*Complex.I) =
      ((if 2*a % d = r % d then u^(2*a) * T * Real.pi else 0 : ℝ):ℂ) := by
    unfold F
    rw [avg_eigen h2 hfix hy hr (hpw (2*a)) (hpw r) hw]
    simp only [y,yr,twist_test hd.pos hu0 hτ]
    split
    · exact hv.symm
    · simp
  rw [← Complex.hasSum_ofReal] at hs ⊢
  have tr := filter_transport baker_verified hN hB hz ht hwa
    (((raw_hasSum hN hB hz ht A).unique hs).trans hv) F
  rw [← proj,← tr]
  convert raw_hasSum hN hB hz ht (filterResidue d r A) using 1
  refine Finset.sum_congr rfl fun l _ => ?_
  apply congrArg (fun v => v * Complex.log (1 - t*z^l.val))
  let b := (z^l.val)⁻¹
  have hb : b^N = 1 := by
    unfold b
    rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,inv_one]
  have hb' : (t*z^l.val)⁻¹ = b*(u:ℂ) := by simp [t,b,mul_comm]
  rw [rawWeight,rawWeight,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb',mul_pow,← mul_assoc]
  have hf : τ (((-(A j / (N:ℚ)):ℚ):ℂ)*b^j) = ((-(A j / (N:ℚ)):ℚ):ℂ)*b^j := by
    rw [map_mul,map_ratCast,map_pow,hfix _ _ hN hb]
  rw [show F = ratioAvg τ yr (2*d) from rfl,avg_eigen h2 hfix (pow_ne_zero _ hu0)
    hr (hpw j) (hpw r) hf]
  simp only [filterResidue,yr,twist_test hd.pos hu0 hτ]
  split <;> simp [mul_assoc,N]

theorem exact_projection (hd : d.Prime) (hc : 1 < c) (hp : p.Prime)
    (hc1 : c.num.natAbs.factorization p = 1) (hc2 : ¬ p ∣ c.den)
    (hu : u^(2*d) = (c:ℝ)) (hT : CyclotomicCoefficient (T:ℂ))
    (hs : HasSum (term 1 (c^12) (d*24) A) (u^(2*a) * T * Real.pi)) :
    HasSum (term 1 (c^12) (d*24) (filterResidue d (2*a) A)) (u^(2*a) * T * Real.pi) := by
  simpa using projection_components (a:=a) (2*a) hd hc hp hc1 hc2 hu hT hs

#print axioms selected_shape
#print axioms projection_components
#print axioms exact_projection

end BBP.Forced
end
