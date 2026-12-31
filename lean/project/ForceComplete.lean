import ForceExamples

/-! # Exhaustion of the factors detected by finite primes in Section 6.1

The complementary polynomial is monic. At an eligible prime each of its
monic factors has value at 1 of nonnegative valuation, since all its roots
are units. Thus no cancellation can mask a further factor. -/

noncomputable section
namespace BBP.Forced
open BBP.Prime13 Polynomial
set_option maxHeartbeats 1300000

variable {B : ℚ} {L p N d : ℕ} {v : LocalValue} {D G f : ℚ[X]}

private theorem prod_nonneg (s : Multiset ℂ)
    (hne : (s.map (fun a => 1 - a)).prod ≠ 0)
    (h : ∀ a ∈ s, 0 ≤ v.v (1 - a)) :
    0 ≤ v.v (s.map (fun a => 1 - a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [v.one]
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hne ⊢
    rw [v.mul _ _ (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    exact add_nonneg (h x (Multiset.mem_cons_self _ _))
      (ih (right_ne_zero_of_mul hne) fun a ha => h a (Multiset.mem_cons_of_mem ha))

theorem eval_nonneg (hL : 0 < L) (hb : (B:ℂ) ≠ 0) (hv : v.v (B:ℂ) = 0)
    (hf : f.Monic) (hdiv : f ∣ X^L - C B) (hne : f.eval 1 ≠ 0) :
    0 ≤ v.v ((f.eval 1 : ℚ) : ℂ) := by
  let g := f.map (algebraMap ℚ ℂ)
  have hm : g.Monic := hf.map _
  have he : g.eval 1 = ((f.eval 1 : ℚ) : ℂ) := by
    unfold g
    rw [eval_map, ← map_one (algebraMap ℚ ℂ), eval₂_at_apply]
    simp
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hm] at he
  rw [← he]
  refine prod_nonneg _ (by rw [he]; exact Rat.cast_ne_zero.mpr hne) ?_
  intro a ha
  have hx := (mem_roots hm.ne_zero).mp ha
  change eval a (f.map (algebraMap ℚ ℂ)) = 0 at hx
  rw [eval_map_algebraMap] at hx
  obtain ⟨q,hq⟩ := hdiv
  have e := congrArg (aeval a) hq
  rw [map_sub,map_pow,aeval_X,aeval_C,map_mul,hx,zero_mul] at e
  have hp : a^L = (B:ℂ) := by simpa using sub_eq_zero.mp e
  have ha0 : a ≠ 0 := fun h => hb (by rw [← hp,h,zero_pow hL.ne'])
  have ha1 : 1 ≠ a := by
    intro h
    rw [← h] at hx
    have : g.eval 1 = 0 := by unfold g; rw [eval_map_algebraMap]; exact hx
    rw [← (IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hm,this] at he
    exact Rat.cast_ne_zero.mpr hne he.symm
  have he' := congrArg v.v hp
  rw [v.power ha0,hv] at he'
  exact v.nonneg ha0 ha1 ((mul_eq_zero.mp he').resolve_left (by positivity))

/-- All irreducible factors detected by the proposition divide the
displayed product. The proof works for any number of complementary factors. -/
theorem exhaustive (hL : 0 < L) (hB : 1 < |B|)
    (hm : D.Monic) (hg : X^L - C B = D*G) (hG : G.eval 1 ≠ 0)
    (hN : ¬ p ∣ (G.eval 1).num.natAbs)
    (hf : f.Monic) (hi : Irreducible f) (hdiv : f ∣ X^L - C B)
    (hp : p.Prime) (hpB : ¬ p ∣ B.num.natAbs) (hpD : ¬ p ∣ B.den)
    (hp1 : p ∣ (f.eval 1).num.natAbs) : f ∣ D := by
  rw [hg] at hdiv
  rcases hi.prime.dvd_or_dvd hdiv with h|h
  · exact h
  obtain ⟨q,hq⟩ := h
  have hqM : q.Monic := by
    apply hf.of_mul_monic_left
    rw [← hq]
    apply hm.of_mul_monic_left
    rw [← hg]
    exact monic_X_pow_sub_C _ hL.ne'
  have hqd : q ∣ X^L - C B := by rw [hg,hq,← mul_assoc]; exact dvd_mul_left _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := place_exists p
  have hb := base_ne_zero hB
  have hvB : v.v (B:ℂ) = 0 := by
    rw [of_rat hv (Rat.cast_ne_zero.mp hb),
        Nat.factorization_eq_zero_of_not_dvd hpB,Nat.factorization_eq_zero_of_not_dvd hpD,sub_self]
  have hvg : v.v ((G.eval 1 : ℚ) : ℂ) ≤ 0 := by
    rw [of_rat hv hG,Nat.factorization_eq_zero_of_not_dvd hN,Nat.cast_zero]
    simp
  rw [hq,eval_mul] at hG hvg
  have h0 := left_ne_zero_of_mul hG
  have h1 := right_ne_zero_of_mul hG
  have hpos := positive_of_numerator hp hv h0 hp1
  have hnonneg := eval_nonneg hL hb hvB hqM hqd h1
  rw [Rat.cast_mul,v.mul _ _ (Rat.cast_ne_zero.mpr h0) (Rat.cast_ne_zero.mpr h1)] at hvg
  exact (not_lt.mpr hvg (add_pos_of_pos_of_nonneg hpos hnonneg)).elim

def Complete (d : ℕ) (c : ℚ) (D : ℚ[X]) : Prop :=
  ∀ (f : ℚ[X]) (p : ℕ), f.Monic → Irreducible f → f ∣ X^24 - C (c^12) →
    p.Prime → ¬ p ∣ d*24 → ¬ p ∣ (c^12).num.natAbs → ¬ p ∣ (c^12).den →
    p ∣ (f.eval 1).num.natAbs → f ∣ D

theorem three_complete :
    Complete 3 2 D2 ∧ Complete 5 3 D3 ∧ Complete 5 (3/2) D32 := by
  refine ⟨?_,?_,?_⟩
  · intro f p hf hi hdiv hp hN
    apply exhaustive (by decide) (by norm_num) D2_degree.1 D2_complement
      (by rw [G2_one]; norm_num) _ hf hi hdiv hp
    intro h
    exact hN (dvd_trans h (by rw [G2_one]; decide +kernel))
  · intro f p hf hi hdiv hp hN
    apply exhaustive (by decide) (by norm_num) D3_degree.1 D3_complement
      (by rw [G3_one]; norm_num) _ hf hi hdiv hp
    intro h
    exact hN (hp.dvd_of_dvd_pow (dvd_trans h
      (show (G3.eval 1).num.natAbs ∣ (5*24:ℕ)^2 by rw [G3_one]; decide +kernel)))
  · intro f p hf hi hdiv hp hN
    apply exhaustive (by decide) (by norm_num) D32_degree.1 D32_complement
      (by rw [G32_one]; norm_num) _ hf hi hdiv hp
    intro h
    exact hN (dvd_trans h (by rw [G32_one]; decide +kernel))

/-- The shifted copies of D give an explicit basis of the candidates. -/
theorem shift_basis (hn : D ≠ 0) :
    ∃ b : Module.Basis (Fin (24 - D.natDegree)) ℚ (candidates D),
      ∀ j, (b j : ℚ[X]) = X^j.val * D := by
  have hi : Function.Injective (multiply D) := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ hn h)
  unfold candidates
  refine ⟨(degreeLT.basis ℚ _).map (LinearEquiv.ofInjective (multiply D) hi),?_⟩
  intro j
  rw [Module.Basis.map_apply]
  change D * ((degreeLT.basis ℚ _ j).val) = _
  rw [degreeLT.basis_val,mul_comm]

#print axioms shift_basis
#print axioms eval_nonneg
#print axioms exhaustive
#print axioms three_complete

end BBP.Forced
end
