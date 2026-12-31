import ForceResidue

/-! # A projection that keeps the original coefficients on one residue -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p d : ℕ} {u : ℝ} {c : ℚ}

theorem twist_fixes_quadratic (σ : RadAut) {x : ℝ} (hx : (x:ℂ)^2 = c) :
    twistQ σ x = x := by
  have e : σ (x:ℂ)^2 = (x:ℂ)^2 := by rw [← map_pow,hx,map_ratCast]
  apply σ.injective
  rw [twistQ_apply,Complex.conj_ofReal]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h <;> simp [h]

theorem some_twist (hd : d.Prime) (hc : 1 < c) (hp : p.Prime)
    (hc1 : c.num.natAbs.factorization p = 1) (hc2 : ¬ p ∣ c.den)
    (hu : u ≠ 0) (hu' : u^(2*d) = (c:ℝ)) :
    ∃ τ : RadAut, (∀ (n : ℕ) (z : ℂ), 0 < n → z^n = 1 → τ z = z) ∧
      IsPrimitiveRoot (τ (u:ℂ) / u) d := by
  have h2d : 0 < 2*d := Nat.mul_pos (by decide) hd.pos
  have h : (u:ℂ)^(2*d) = (c:ℂ) := by exact_mod_cast hu'
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  have hnr : ¬RatReal (u^2) := by
    intro hr
    have h1 := residue_of_rational_ratio (a:=0) (j:=1) hd.pos hc hp hc1 hc2 hu hu'
      (by decide) (by simpa using hr)
    have ha := hd.two_le
    simp [offset,Nat.mod_eq_of_lt (show d-1 < d by omega)] at h1
    omega
  obtain ⟨σ,hσ⟩ : ∃ σ : RadAut, twistQ σ (u:ℂ) ≠ u := by
    by_contra! he
    obtain ⟨r,hr⟩ := rational_descent ((rad_alg h2d h).pow 2).isIntegral
      (fun σ => fixed_square σ h2d hu h (he σ))
    exact hnr ⟨r,by exact_mod_cast hr⟩
  refine ⟨twistQ σ,twistQ_root σ,?_⟩
  have hq : ((u^d:ℝ):ℂ)^2 = (c:ℂ) := by
    rw [Complex.ofReal_pow,← pow_mul,Nat.mul_comm]
    exact h
  have he : (twistQ σ (u:ℂ)/u)^d = 1 := by
    rw [div_pow,← map_pow,← Complex.ofReal_pow, twist_fixes_quadratic σ hq]
    exact div_self (by rw [Complex.ofReal_pow]; exact pow_ne_zero _ hn)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply (hd.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one he)).resolve_left
  exact fun h1 => hσ ((div_eq_one_iff_eq hn).mp (orderOf_eq_one_iff.mp h1))

theorem twist_test {τ : RadAut} (hd : 0 < d) (hu : (u:ℂ) ≠ 0)
    (ht : IsPrimitiveRoot (τ (u:ℂ)/u) d) (j k : ℕ) :
    τ ((u:ℂ)^j/(u:ℂ)^k) = (u:ℂ)^j/(u:ℂ)^k ↔ j%d = k%d := by
  let r := τ (u:ℂ)/u
  have hm (n : ℕ) : r^(n%d) = r^n := by
    rw [ht.eq_orderOf]
    exact pow_mod_orderOf r n
  have h0 := (map_ne_zero_iff τ τ.injective).mpr hu
  have he : τ ((u:ℂ)^j/(u:ℂ)^k) = (u:ℂ)^j/(u:ℂ)^k ↔ r^j = r^k := by
    unfold r
    rw [map_div₀,map_pow,map_pow,div_pow,div_pow,
        div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ hu),
        div_eq_div_iff (pow_ne_zero _ hu) (pow_ne_zero _ hu)]
    simp only [mul_comm ((u:ℂ)^j)]
  rw [he,← hm,← hm k]
  exact ⟨ht.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd),fun e => by rw [e]⟩

#print axioms twist_fixes_quadratic
#print axioms some_twist
#print axioms twist_test

end BBP.Forced
end
