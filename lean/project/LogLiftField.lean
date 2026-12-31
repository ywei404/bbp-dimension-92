import AbelDefs

/-! # The roots of unity of ℚ(u,i)

The degree of the cubic generator divides the degree of the compositum,
which is at most six. A primitive eighth root or any additional odd
prime torsion would make that degree a multiple of four.
-/

noncomputable section
namespace BBP.Abel
open Complex Polynomial IntermediateField
set_option maxHeartbeats 2400000

def log_field (u : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({u,I} : Set ℂ)

theorem log_field_u (u : ℂ) : u ∈ log_field u := mem_adjoin_pair_left ℚ u I
theorem log_field_I (u : ℂ) : I ∈ log_field u := mem_adjoin_pair_right ℚ u I

private lemma even_of_cube (x y : ℤ) (h : x^3 = 2*y) : x = 2*(x/2) := by
  by_contra he
  have ho : x = 2*(x/2)+1 := by omega
  have hh : 2*(4*(x/2)^3 + 6*(x/2)^2 + 3*(x/2) - y)+1 = 0 := by
    calc
      _ = (2*(x/2)+1)^3 - 2*y := by ring
      _ = 0 := by rw [← ho,h,sub_self]
  omega

private lemma no_cube (q : ℚ) : q^3 ≠ 2 := by
  intro h
  have e : (q.num : ℚ)^3 = 2*(q.den : ℚ)^3 := by
    have ht : ((q.num : ℚ)/q.den)^3 = 2 := by rw [Rat.num_div_den, h]
    rw [div_pow,div_eq_iff (pow_ne_zero _ (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0))] at ht
    exact ht
  have he : q.num^3 = 2*(q.den:ℤ)^3 := by exact_mod_cast e
  have hn := even_of_cube q.num _ he
  have hd : (q.den:ℤ)^3 = 2*(2*(q.num/2)^3) := by
    have hh : (2*(q.num/2))^3 = 2*(q.den:ℤ)^3 := by rw [← hn, he]
    linarith
  have hden := even_of_cube _ _ hd
  have hn' : 2 ∣ q.num.natAbs := by omega
  have hd' : 2 ∣ q.den := by omega
  have hcop := Nat.dvd_gcd hn' hd'
  rw [show Nat.gcd q.num.natAbs q.den = 1 from q.reduced] at hcop
  norm_num at hcop

private theorem cube_degree {K : Type*} [Field K] [Algebra ℚ K] {x : K} (hx : x^3 = 2) :
    (minpoly ℚ x).natDegree = 3 := by
  have h : Irreducible (X^3 - C (2:ℚ)) :=
    irreducible_X_pow_sub_C_of_prime (by decide) no_cube
  rw [← minpoly.eq_of_irreducible_of_monic h (by simp [hx]) (monic_X_pow_sub_C _ (by decide)),
      natDegree_X_pow_sub_C]

private theorem cube_integral {u : ℂ} (hu : u^3 = 2) : IsIntegral ℚ u :=
  ⟨X^3-C (2:ℚ), monic_X_pow_sub_C _ (by decide), by simp [hu]⟩

private theorem i_integral : IsIntegral ℚ I :=
  ⟨X^2-C (-1:ℚ), monic_X_pow_sub_C _ (by decide), by simp [I_sq]⟩

theorem log_field_finite {u : ℂ} (hu : u^3 = 2) : FiniteDimensional ℚ (log_field u) :=
  finiteDimensional_adjoin_pair (cube_integral hu) i_integral

private theorem log_field_bound {u : ℂ} (hu : u^3 = 2) :
    Module.finrank ℚ (log_field u) ≤ 6 := by
  unfold log_field
  rw [← Set.singleton_union, IntermediateField.adjoin_union]
  refine (IntermediateField.finrank_sup_le _ _).trans ?_
  rw [IntermediateField.adjoin.finrank (cube_integral hu), cube_degree hu,
    IntermediateField.adjoin.finrank i_integral]
  have h : (minpoly ℚ I).natDegree ≤ 2 := by
    have he : aeval I (X^2-C (-1:ℚ)) = 0 := by simp [I_sq]
    have hle := natDegree_le_natDegree (minpoly.min ℚ I (monic_X_pow_sub_C _ (by decide)) he)
    rwa [natDegree_X_pow_sub_C] at hle
  omega

private theorem cyclotomic_dvd {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {z : K} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    n.totient ∣ Module.finrank ℚ K := by
  let : NeZero n := ⟨hn.ne'⟩
  have he := hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)
  have hd := minpoly.degree_dvd (IsIntegral.of_finite ℚ z)
  rwa [← he, natDegree_cyclotomic] at hd

private def imaginary (u : ℂ) : log_field u := ⟨I,log_field_I u⟩

private theorem primitive_i (u : ℂ) : IsPrimitiveRoot (imaginary u) 4 := by
  apply IsPrimitiveRoot.of_map_of_injective (f := (log_field u).val)
  · exact Complex.isPrimitiveRoot_I
  · exact (log_field u).val.injective

theorem log_field_degree {u : ℂ} (hu : u^3 = 2) :
    Module.finrank ℚ (log_field u) = 6 := by
  let := log_field_finite hu
  let x : log_field u := ⟨u, log_field_u u⟩
  have hx : x^3 = 2 := by
    apply (log_field u).val.injective
    rw [map_pow, map_ofNat]
    exact hu
  have h₃ := minpoly.degree_dvd (IsIntegral.of_finite ℚ x)
  rw [cube_degree hx] at h₃
  have h₂ := cyclotomic_dvd (by decide : 0 < 4) (primitive_i u)
  rw [show Nat.totient 4 = 2 by decide] at h₂
  have := Module.finrank_pos (R := ℚ) (M := ↥(log_field u))
  have := log_field_bound hu
  omega

private theorem only_four {n : ℕ} (h : 0 < n) (h4 : 4 ∣ n) (ht : n.totient ∣ 6) :
    n = 4 := by
  obtain ⟨k,rfl⟩ := h4
  by_contra hne
  have hk : 2 < 2*k := by omega
  have hm : Even (2*k) := even_two_mul k
  rw [show 4*k = 2*(2*k) by ring, Nat.totient_two_mul_of_even hm] at ht
  obtain ⟨m,hm⟩ := Nat.totient_even hk
  have hd : 4 ∣ 2 * (2*k).totient := ⟨m,by rw [hm];ring⟩
  exact absurd (hd.trans ht) (by decide)

/-- In every embedding all finite-order elements have fourth power one. -/
theorem log_field_fourth {u z : ℂ} (hu : u^3 = 2) (hz : z ∈ log_field u)
    {n : ℕ} (hn : 0 < n) (h : z^n = 1) : z^4 = 1 := by
  let := log_field_finite hu
  let x : log_field u := ⟨z,hz⟩
  have hx : x^n = 1 := by
    apply (log_field u).val.injective
    rw [map_pow, map_one]
    exact h
  have ho : 0 < orderOf x := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hx) hn
  have hp := (IsPrimitiveRoot.orderOf x).pow_mul_pow_lcm (primitive_i u) ho.ne' (by decide)
  have hm := Nat.lcm_pos ho (by decide : 0 < 4)
  have hd := cyclotomic_dvd hm hp
  rw [log_field_degree hu] at hd
  have hl := only_four hm (Nat.dvd_lcm_right _ _) hd
  have hdiv := Nat.dvd_lcm_left (orderOf x) 4
  rw [hl] at hdiv
  have h4 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have hh := congrArg (log_field u).val h4
  rw [map_pow,map_one] at hh
  exact hh

#print axioms log_field_degree
#print axioms log_field_fourth
end BBP.Abel
