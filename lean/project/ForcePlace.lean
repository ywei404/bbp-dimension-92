import SharpBasis

/-! # The finite prime in Section 6

Pull the factor back by X ↦ X^d before taking the product of root differences.
This produces a root of the required factor and a compatible N-th root in a
single step. The valuation on ℂ is the extension constructed in Section 11. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 Polynomial

variable {p N d L : ℕ} {B : ℚ} {v : LocalValue} {f : ℚ[X]}

theorem of_rat (hv : ∀ n : ℕ, n ≠ 0 → v.v n = (n.factorization p : ℝ))
    {r : ℚ} (hr : r ≠ 0) :
    v.v (r : ℂ) = (r.num.natAbs.factorization p : ℝ) - (r.den.factorization p : ℝ) := by
  have hn := Rat.num_ne_zero.mpr hr
  have hd := r.den_pos.ne'
  have h : v.v (r.num : ℂ) = (r.num.natAbs.factorization p : ℝ) := by
    rw [← hv _ (Int.natAbs_pos.mpr hn).ne', ← Int.cast_natCast,
        Int.natCast_natAbs, abs_eq_max_neg]
    rcases le_total (-r.num) r.num with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Int.cast_neg, v.neg]
  have h0 : (r.den : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Rat.cast_def, div_eq_mul_inv, v.mul _ _ (by exact_mod_cast hn) (inv_ne_zero h0),
      h, v.inv h0, hv _ hd, sub_eq_add_neg]

theorem positive_of_numerator (hp : p.Prime)
    (hv : ∀ n : ℕ, n ≠ 0 → v.v n = (n.factorization p : ℝ))
    {r : ℚ} (hr : r ≠ 0) (h : p ∣ r.num.natAbs) : 0 < v.v (r : ℂ) := by
  have hd : ¬p ∣ r.den := by
    intro hc
    exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd h hc)
  have hn := (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr)).ne'
  rw [of_rat hv hr, Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, sub_zero]
  exact_mod_cast hp.factorization_pos_of_dvd hn h

private theorem product_witness (s : Multiset ℂ)
    (hne : (s.map (fun a => 1 - a)).prod ≠ 0)
    (hp : 0 < v.v (s.map (fun a => 1 - a)).prod) :
    ∃ a ∈ s, 0 < v.v (1 - a) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, v.one, lt_self_iff_false] at hp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hp hne
    by_cases hx : 0 < v.v (1-x)
    · exact ⟨x, Multiset.mem_cons_self _ _, hx⟩
    rw [v.mul _ _ (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hp
    obtain ⟨a,ha,hpos⟩ := ih (right_ne_zero_of_mul hne) (by linarith)
    exact ⟨a, Multiset.mem_cons_of_mem ha, hpos⟩

theorem pullback_root (hd : 0 < d) (hm : f.Monic)
    (hdiv : f ∣ X^L - C B) (hb : B ≠ 1)
    (hp : p.Prime) (hv : ∀ n : ℕ, n ≠ 0 → v.v n = (n.factorization p : ℝ))
    (h : p ∣ (f.eval 1).num.natAbs) :
    ∃ a : ℂ, aeval (a^d) f = 0 ∧ a^(d*L) = (B:ℂ) ∧ 0 < v.v (1 - a) := by
  have h1 : f.eval 1 ≠ 0 := by
    intro e
    obtain ⟨g,hg⟩ := hdiv
    have he := congrArg (eval (1:ℚ)) hg
    simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_mul, e, zero_mul] at he
    exact hb (sub_eq_zero.mp he).symm
  let g := (f.comp (X^d)).map (algebraMap ℚ ℂ)
  have hmon : g.Monic :=
    (hm.comp (monic_X_pow d) (by rw [natDegree_X_pow]; exact hd.ne')).map _
  have hev : g.eval 1 = ((f.eval (1:ℚ) : ℚ) : ℂ) := by
    change eval 1 ((f.comp (X^d)).map (algebraMap ℚ ℂ)) = _
    rw [eval_map, ← map_one (algebraMap ℚ ℂ), eval₂_at_apply, eval_comp,
        eval_pow, eval_X, one_pow]
    simp
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hmon] at hev
  obtain ⟨a,ha,ha'⟩ := product_witness (v:=v) g.roots
    (by rw [hev]; exact Rat.cast_ne_zero.mpr h1)
    (by rw [hev]; exact positive_of_numerator hp hv h1 h)
  have hroot := (mem_roots hmon.ne_zero).mp ha
  change eval a ((f.comp (X^d)).map (algebraMap ℚ ℂ)) = 0 at hroot
  rw [eval_map_algebraMap, aeval_comp, map_pow, aeval_X] at hroot
  refine ⟨a,hroot,?_,ha'⟩
  obtain ⟨q,hq⟩ := hdiv
  have he := congrArg (aeval (a^d)) hq
  rw [map_sub, map_pow, aeval_X, aeval_C, map_mul, hroot, zero_mul] at he
  rw [pow_mul]
  simpa using sub_eq_zero.mp he

#print axioms of_rat
#print axioms positive_of_numerator
#print axioms pullback_root

end BBP.Forced
end
