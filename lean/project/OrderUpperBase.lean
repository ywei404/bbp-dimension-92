import SharpBasis

-- Normalization.lean
/-!
# Normalization of a nonunit

The computations are valid before division in an arbitrary commutative ring.
An evaluation at x with x^p ≡ b modulo p² models the local quotient. The map f models
reduction modulo p. A separate unit criterion is stated at the end.
-/
noncomputable section
namespace BBP.Prime13

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem shift_taylor (p n : ℕ) (x t : R) :
    ∃ z : R, (x + p * t) ^ (n + 1) =
      x ^ (n + 1) + ((n : R) + 1) * p * x ^ n * t + (p : R) ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (x + p * t) + ((n : R) + 1) * x ^ n * t ^ 2, ?_⟩
    rw [pow_succ (x + p * t) (n + 1), hz, Nat.cast_succ]
    ring

/-- The shift by a multiple of p disappears modulo p² after taking a pth power. -/
theorem shift_power {p : ℕ} (hp : 0 < p) (x t : R) :
    ∃ z : R, (x + p * t) ^ p = x ^ p + (p : R) ^ 2 * z := by
  obtain ⟨z, hz⟩ := shift_taylor p (p - 1) x t
  rw [← Nat.cast_succ, Nat.sub_add_cancel hp, show (p - 1).succ = p from
    Nat.sub_add_cancel hp] at hz
  exact ⟨x ^ (p - 1) * t + z, by rw [hz]; ring⟩

variable {p : ℕ} [Fact p.Prime] [CharP S p]

/-- If Y^p = p U, the quotient of the pth power of Y T + p k by p can
be chosen with reduction equal to the reduction of U times T^p. -/
theorem normalize_power (f : R →+* S) (Y U T k : R)
    (hy : Y ^ p = p * U) :
    ∃ Q : R, (Y * T + p * k) ^ p = p * Q ∧ f Q = f U * f T ^ p := by
  obtain ⟨z, hz⟩ := shift_power (Fact.out : p.Prime).pos (Y * T) k
  refine ⟨U * T ^ p + p * z, ?_, ?_⟩
  · rw [hz, mul_pow, hy]
    ring
  · simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_natCast,
      CharP.cast_eq_zero S p, zero_mul, add_zero]

private theorem split_at_integer (P : Polynomial ℤ) (b : ℤ) :
    ∃ T : Polynomial ℤ, P - C (P.eval b) = (X - C b) * T := by
  exact (dvd_iff_isRoot.mpr (by simp [IsRoot]))

private theorem frobenius_specialize (f : R →+* S) (x : R) (b : ℤ)
    (hz : f x ^ p = (b : S)) (T : Polynomial ℤ) :
    f (aeval x T) ^ p = ((T.eval b : ℤ) : S) := by
  obtain ⟨L, hL⟩ := split_at_integer T b
  have he := congrArg (fun P : Polynomial ℤ => aeval x P) hL
  simp only [_root_.map_sub, _root_.map_mul, aeval_X, aeval_C, algebraMap_int_eq] at he
  have he' : aeval x T = (x - b) * aeval x L + ((T.eval b : ℤ) : R) := sub_eq_iff_eq_add.mp he
  rw [he', _root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_intCast,
    _root_.map_intCast, ← frobenius_def, _root_.map_add, _root_.map_mul, _root_.map_sub,
    _root_.map_intCast, _root_.map_intCast, frobenius_def, hz, sub_self, zero_mul, zero_add]

/-- The normalization formula for an integral lift of the degree p quotient
ring. The output does not assume any invertibility of U or of its reduction. -/
theorem normalized_nonunit (f : R →+* S) (x : R) (b : ℤ)
    (hx : (p : R) ^ 2 ∣ x ^ p - (b : R)) (U P : Polynomial ℤ)
    (hu : C (p : ℤ) * U = (X - C b) ^ p - X ^ p + C b)
    (hP : (p : ℤ) ∣ P.eval b) :
    ∃ Q : R, (aeval x P) ^ p = p * Q ∧
      f Q = f (aeval x U) * (((derivative P).eval b : ℤ) : S) := by
  obtain ⟨d, hd⟩ := hx
  have hz : f x ^ p = (b : S) := by
    have h := congrArg f hd
    simpa only [_root_.map_sub, _root_.map_pow, _root_.map_mul, _root_.map_natCast,
      _root_.map_intCast, CharP.cast_eq_zero S p, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_eq_zero] using h
  have hy : (x - b) ^ p = p * (aeval x U + (p : R) * d) := by
    have he := congrArg (fun A : Polynomial ℤ => aeval x A) hu
    have he' : p * aeval x U = (x - b) ^ p - x ^ p + b := by simpa using he
    linear_combination hd - he'
  obtain ⟨T, ht⟩ := split_at_integer P b
  have hT : (derivative P).eval b = T.eval b := by
    have h := congrArg (fun A : Polynomial ℤ => derivative A) ht
    simp only [_root_.map_sub, derivative_C, derivative_mul, derivative_X, sub_zero,
      one_mul] at h
    rw [h]
    simp
  obtain ⟨k, hk⟩ := hP
  have he := congrArg (fun A : Polynomial ℤ => aeval x A) ht
  have hpx : aeval x P = (x - b) * aeval x T + p * (k : R) := by
    apply sub_eq_iff_eq_add.mp
    simpa [hk] using he
  rw [hpx, hT, ← frobenius_specialize f x b hz T]
  simpa only [_root_.map_add, _root_.map_mul, _root_.map_natCast, CharP.cast_eq_zero S p,
    zero_mul, add_zero] using normalize_power f _ _ (aeval x T) (k : R) hy

/-- If the norm argument has certified Q to be a unit, the auxiliary
polynomial and the residue of the derivative are both units after reduction. -/
theorem units_of_normalization (f : R →+* S) (Q U : R) (c : S)
    (hq : IsUnit Q) (he : f Q = f U * c) : IsUnit (f U) ∧ IsUnit c := by
  obtain ⟨u, hu⟩ := hq.map f
  have hi : f U * c * (↑u⁻¹ : S) = 1 := by rw [← he, ← hu]; simp
  constructor
  · exact ⟨⟨f U, c * (↑u⁻¹ : S), by rw [← mul_assoc, hi], by
      rw [mul_comm, ← mul_assoc, hi]⟩, rfl⟩
  · exact ⟨⟨c, f U * (↑u⁻¹ : S), by rw [← mul_assoc, mul_comm c, hi], by
      rw [mul_comm, ← mul_assoc, mul_comm c, hi]⟩, rfl⟩

#print axioms shift_power
#print axioms normalize_power
#print axioms normalized_nonunit
#print axioms units_of_normalization

end BBP.Prime13
end

-- ConstructAverage.lean
/-! Averaging over the distinct restrictions of automorphisms fixing ζ.
Only their values at a primitive N-th root and a square root of two
are needed. The averaging operator is an unnormalized rational trace. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2000000

variable {N : ℕ} {z b ζ : ℂ}

def Phase (b : ℂ) (N : ℕ) (y : ℂ) : Prop :=
  ∃ u : ℂ, u^N = 1 ∧ y = b*u

theorem sqrt_sign (hb : b^2 = 2) (σ : AutC) : σ b = b ∨ σ b = -b := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,hb,map_ofNat]

theorem phase_commute [NeZero N] (hz : IsPrimitiveRoot z N) (hb : b^2 = 2)
    {y : ℂ} (hy : Phase b N y) (σ τ : AutC) : σ (τ y) = τ (σ y) := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hu
  have h (ρ : AutC) : (ρ z)^N = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
  obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one (h σ)
  obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one (h τ)
  have hc : σ (τ z) = τ (σ z) := by
    rw [← hk,← hj,map_pow,map_pow,← hj,← hk,← pow_mul,← pow_mul,Nat.mul_comm j]
  have hd : σ (τ b) = τ (σ b) := by
    rcases sqrt_sign hb σ with he|he <;> rcases sqrt_sign hb τ with hf|hf <;>
      simp only [he,hf,map_neg]
  simp only [map_mul,map_pow,hc,hd]

structure OrbitAverage (N : ℕ) (b ζ : ℂ) where
  F : ℂ →ₗ[ℚ] ℂ
  D : ℕ
  pos : 0 < D
  fixed : ∀ y, (∀ τ : AutC, τ ζ = ζ → τ y = y) → F y = D*y
  mul : ∀ u, (∀ τ : AutC, τ ζ = ζ → τ u = u) → ∀ y, F (u*y) = u*F y
  inv : ∀ y, Phase b N y → ∀ r : ℕ, ∀ τ : AutC, τ ζ = ζ →
    F ((τ y)⁻¹^r) = F (y⁻¹^r)
  commute : ∀ y, Phase b N y → ∀ r : ℕ, ∀ τ : AutC,
    τ (F (y⁻¹^r)) = F ((τ y)⁻¹^r)
  alg : ∀ y, IsAlgebraic ℚ y → IsAlgebraic ℚ (F y)

theorem orbit_average_exists (hN : 0 < N) (hz : IsPrimitiveRoot z N)
    (hb : b^2 = 2) (ζ : ℂ) : Nonempty (OrbitAverage N b ζ) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let idx (τ : AutC) := (τ z, τ b)
  let S := ((primitiveRoots N ℂ) ×ˢ ({b,-b} : Finset ℂ)).filter
    (fun x => ∃ τ : AutC, τ ζ = ζ ∧ idx τ = x)
  have hmem (τ : AutC) (h : τ ζ = ζ) : idx τ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,τ,h,rfl⟩
    · exact (mem_primitiveRoots hN).mpr (hz.map_of_injective τ.injective)
    · simpa only [idx,Finset.mem_insert,Finset.mem_singleton] using sqrt_sign hb τ
  have hsel (x : ℂ × ℂ) : ∃ τ : AutC, τ ζ = ζ ∧ (x ∈ S → idx τ = x) := by
    by_cases h : x ∈ S
    · obtain ⟨τ,hτ,he⟩ := (Finset.mem_filter.mp h).2
      exact ⟨τ,hτ,fun _ => he⟩
    · exact ⟨1,rfl,fun hx => (h hx).elim⟩
  choose T fixT valT using hsel
  let F : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun y => ∑ i ∈ S, T i y
      map_add' := by intros; simp only [map_add,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [RingHom.id_apply,Rat.smul_def,map_mul,map_ratCast,Finset.mul_sum] }
  have agree {σ τ : AutC} (h : idx σ = idx τ) {y : ℂ} (hy : Phase b N y) : σ y = τ y := by
    obtain ⟨u,hu,rfl⟩ := hy
    obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hu
    have h1 : σ z = τ z := congrArg Prod.fst h
    have h2 : σ b = τ b := congrArg Prod.snd h
    rw [map_mul,map_pow,h1,h2,map_mul,map_pow]
  refine ⟨F,S.card,Finset.card_pos.mpr ⟨_,hmem 1 rfl⟩,?_,?_,?_,?_,?_⟩
  · intro y hy
    change ∑ i ∈ S, T i y = _
    simp only [fun i => hy (T i) (fixT i),Finset.sum_const,nsmul_eq_mul]
  · intro u hu y
    change ∑ i ∈ S, T i (u*y) = u * ∑ i ∈ S, T i y
    simp only [map_mul,fun i => hu (T i) (fixT i),Finset.mul_sum]
  · intro y hy r τ hτ
    change ∑ i ∈ S, T i ((τ y)⁻¹^r) = ∑ i ∈ S, T i (y⁻¹^r)
    let act (x : ℂ × ℂ) := (τ x.1,τ x.2)
    have comp (i : ℂ × ℂ) (hi : i ∈ S) : idx ((T i).trans τ) = act i := by
      change act (idx (T i)) = _
      rw [valT i hi]
    have mem (i : ℂ × ℂ) (hi : i ∈ S) : act i ∈ S := by
      rw [← comp i hi]
      apply hmem
      change τ (T i ζ) = ζ
      rw [fixT,hτ]
    refine Finset.sum_bij (fun i _ => act i) mem ?_ ?_ ?_
    · intro i _ j _ hij
      exact Prod.ext (τ.injective (congrArg Prod.fst hij)) (τ.injective (congrArg Prod.snd hij))
    · intro i hi
      have h : τ.symm ζ = ζ := by apply τ.injective; rw [τ.apply_symm_apply,hτ]
      refine ⟨idx ((T i).trans τ.symm),hmem _ ?_,?_⟩
      · change τ.symm (T i ζ) = ζ
        rw [fixT,h]
      · change (τ (τ.symm (T i z)),τ (τ.symm (T i b))) = i
        rw [τ.apply_symm_apply,τ.apply_symm_apply]
        exact valT i hi
    · intro i hi
      have he : τ (T i y) = T (act i) y :=
        agree ((comp i hi).trans (valT _ (mem i hi)).symm) hy
      rw [map_pow,map_pow,map_inv₀,map_inv₀,phase_commute hz hb hy (T i) τ,he]
  · intro y hy r τ
    change τ (∑ i ∈ S, T i (y⁻¹^r)) = ∑ i ∈ S, T i ((τ y)⁻¹^r)
    simp only [map_sum,map_pow,map_inv₀,fun i => phase_commute hz hb hy τ (T i)]
  · intro y hy
    change IsAlgebraic ℚ (∑ i ∈ S, T i y)
    have hsum (U : Finset (ℂ × ℂ)) : IsAlgebraic ℚ (∑ i ∈ U, T i y) := by
      induction U using Finset.induction_on with
      | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ))
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi]
        refine IsAlgebraic.add ?_ ih
        obtain ⟨P,hP,he⟩ := hy
        refine ⟨P,hP,?_⟩
        change aeval ((T i).toAlgHom y) P = 0
        rw [aeval_algHom_apply,he,map_zero]
    exact hsum S

#print axioms phase_commute
#print axioms orbit_average_exists
end BBP.Prime13
end

-- Padic.lean
/-! The integral order generated by the radical and its reduction. -/
noncomputable section
namespace BBP.Prime13
open Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 2200000

namespace Padic
variable {p : ℕ} [hp : Fact p.Prime] {x ζ : ℂ}

theorem small_zero (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hr : conj x = x)
    {P : ℤ[X]} (hd : P.natDegree < p) (he : aeval x P = 0) : P = 0 := by
  classical
  by_contra hn
  have h0 : x ≠ 0 := by
    intro h
    have h2 : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0 := by positivity
    exact h2 (hx.symm.trans (by rw [h,zero_pow hp.out.ne_zero]))
  let g : Fin p → ℂ := fun i => ζ ^ i.val * x
  have hi : Function.Injective g := by
    intro i j hij
    exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ h0 hij))
  let S := Finset.univ.image g
  have hs : S.card = p := by simp [S,Finset.card_image_of_injective _ hi]
  have sub : S.val ≤ P.aroots ℂ := by
    rw [Multiset.le_iff_subset S.nodup]
    intro z hz'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz')
    rw [mem_aroots,and_iff_right hn]
    obtain ⟨σ,hσ,_⟩ := dyadic_twist_all ho (show (ζ^i.val)^p = 1 by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]) hx hr
    change aeval (ζ^i.val*x) P = 0
    rw [← hσ,aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
      aeval_algHom_apply,← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
      he,_root_.map_zero]
  have h := Multiset.card_le_card sub
  rw [aroots_def,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Finset.card_val,hs] at h
  exact (Nat.not_le.mpr hd) (h.trans natDegree_map_le)

omit [Fact p.Prime] in
private theorem lower {S : Type*} [CommRing S] (w : S) (h : 0 < p)
    (D : ℤ) (hx : (D:ℂ)*x^p = 1) (hw : (D:S)*w^p = 1)
    (P : ℤ[X]) : ∃ (m : ℕ) (Q : ℤ[X]), Q.natDegree < p ∧
      aeval x Q = (D:ℂ)^m * aeval x P ∧ aeval w Q = (D:S)^m * aeval w P := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
    obtain ⟨m,Q,hQ,h₁,h₂⟩ := hA
    obtain ⟨n,T,hT,h₃,h₄⟩ := hB
    refine ⟨m+n,C (D^n)*Q + C (D^m)*T,?_,?_,?_⟩
    · exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) hQ)
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) hT))
    · simp [h₁,h₃,pow_add]
      ring
    · simp [h₂,h₄,pow_add]
      ring
  | monomial n z =>
    refine ⟨n/p, C z * X^(n%p),?_,?_,?_⟩
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact Nat.mod_lt _ h)
    all_goals
      rw [← C_mul_X_pow_eq_monomial]
      simp
    · have hj : x^n = x^(n%p) * (x^p)^(n/p) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      rw [hj,show (D:ℂ)^(n/p) * (z * (x^(n%p) * (x^p)^(n/p))) =
        z * x^(n%p) * ((D:ℂ) * x^p)^(n/p) by rw [mul_pow]; ring,hx,one_pow,mul_one]
    · have hj : w^n = w^(n%p) * (w^p)^(n/p) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      rw [hj,show (D:S)^(n/p) * (z * (w^(n%p) * (w^p)^(n/p))) =
        z * w^(n%p) * ((D:S) * w^p)^(n/p) by rw [mul_pow]; ring,hw,one_pow,mul_one]

abbrev Order (x : ℂ) := (aeval x : ℤ[X] →ₐ[ℤ] ℂ).range

def point (x : ℂ) : Order x := ⟨x,X,aeval_X x⟩

theorem reduce_order {S : Type*} [CommRing S] (w : S)
    (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hr : conj x = x)
    (hw : (2:S)^((p+1)/2)*w^p = 1) :
    ∃ f : Order x →+* S, f (point x) = w := by
  classical
  let D : ℤ := 2^((p+1)/2)
  have hD : (D:ℂ)*x^p = 1 := by simp [D,hx]
  have hW : (D:S)*w^p = 1 := by simpa [D] using hw
  have zero (P : ℤ[X]) (h : aeval x P = 0) : aeval w P = 0 := by
    obtain ⟨m,Q,hQ,h₁,h₂⟩ := lower w hp.out.pos D hD hW P
    have he := small_zero ho hz hx hr hQ (by rw [h₁,h,mul_zero])
    rw [he,_root_.map_zero] at h₂
    have ht := congrArg (fun z : S => z * (w^p)^m) h₂
    rw [zero_mul,mul_right_comm,← mul_pow,hW,one_pow,one_mul] at ht
    exact ht.symm
  have agree (A B : ℤ[X]) (h : aeval x A = aeval x B) : aeval w A = aeval w B := by
    exact sub_eq_zero.mp (by rw [← _root_.map_sub]; exact zero _ (by rw [_root_.map_sub,h,sub_self]))
  have rep (a : Order x) : ∃ P : ℤ[X], aeval x P = (a:ℂ) := a.property
  choose P hP using rep
  let f : Order x →+* S := {
    toFun := fun a => aeval w (P a)
    map_zero' := by rw [← _root_.map_zero (aeval w : ℤ[X] →ₐ[ℤ] S)]; exact agree _ _ (by rw [hP,_root_.map_zero]; rfl)
    map_one' := by rw [← _root_.map_one (aeval w : ℤ[X] →ₐ[ℤ] S)]; exact agree _ _ (by rw [hP,_root_.map_one]; rfl)
    map_add' := by
      intro a b
      rw [← _root_.map_add]
      exact agree _ _ (by rw [hP,_root_.map_add,hP,hP]; rfl)
    map_mul' := by
      intro a b
      rw [← _root_.map_mul]
      exact agree _ _ (by rw [hP,_root_.map_mul,hP,hP]; rfl) }
  refine ⟨f,?_⟩
  change aeval w (P (point x)) = w
  exact (agree _ X (by rw [hP,aeval_X];rfl)).trans (aeval_X w)

end Padic
#print axioms Padic.small_zero
#print axioms Padic.reduce_order
end BBP.Prime13
end

-- ConstructCyclo.lean
/-! Lifting cyclotomic actions and killing the higher p-power phases.
The argument uses only finite restrictions of rational automorphisms. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2000000

variable {p n N : ℕ} {ζ b u : ℂ}

theorem aut_power_root (hn : 0 < n) {a : ℕ} (ha : a.Coprime n) :
    ∃ σ : AutC, ∀ z : ℂ, z^n = 1 → σ z = z^a := by
  have : NeZero n := ⟨hn.ne'⟩
  let w := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨σ,hσ⟩ := OrbitFactor.root_transport hn hw (hw.pow_of_coprime a ha)
  refine ⟨σ,?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one hz
  rw [map_pow,hσ,← pow_mul,← pow_mul,Nat.mul_comm a]

theorem prime_independent (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (hn : 0 < n) (hc : p.Coprime n) (τ : AutC) :
    ∃ σ : AutC, σ ζ = ζ ∧ ∀ z : ℂ, z^n = 1 → σ z = τ z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ht : (τ ζ / ζ)^p = 1 := by
    rw [div_pow,← map_pow,hz.pow_eq_one,map_one,div_one]
  obtain ⟨j,_,hj⟩ := (hz.pow_of_coprime n hc.symm).eq_pow_of_pow_eq_one ht
  have hval : ζ^(n*j+1) = τ ζ := by
    rw [pow_succ,pow_mul,hj,div_mul_cancel₀ _ (hz.ne_zero hp.ne_zero)]
  have c1 : (n*j+1).Coprime n := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (n*j+1) n)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (n*j+1) n) j)
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.dvd_one.mp h
  have c2 : (n*j+1).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h1 := (hz.pow_eq_one_iff_dvd _).mpr h
    rw [hval] at h1
    have h2 : ζ = 1 := τ.injective (h1.trans (map_one τ).symm)
    have := hz.dvd_of_pow_eq_one 1 (by simpa using h2)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hp.one_lt) this
  obtain ⟨ρ,hρ⟩ := aut_power_root (Nat.mul_pos hn hp.pos) (c1.mul_right c2)
  refine ⟨ρ.symm.trans τ,?_,?_⟩
  · have he : ρ ζ = τ ζ := by
      rw [hρ ζ (by rw [Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]),hval]
    change τ (ρ.symm ζ) = ζ
    have he' : ρ.symm ζ = τ.symm ζ := by
      obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one
        (show (τ.symm ζ)^p = 1 by rw [← map_pow,hz.pow_eq_one,map_one])
      apply ρ.injective
      rw [ρ.apply_symm_apply,← hk,map_pow,he,← map_pow,hk,τ.apply_symm_apply]
    rw [he',τ.apply_symm_apply]
  · intro z h
    have he : ρ z = z := by rw [hρ z (by rw [pow_mul,h,one_pow]),pow_succ,pow_mul,h,one_pow,one_mul]
    have he' : ρ.symm z = z := by apply ρ.injective; rw [ρ.apply_symm_apply,he]
    change τ (ρ.symm z) = _
    rw [he']

theorem phase_lift (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hn : 0 < n) (hc : p.Coprime n) (hu : u^n = 1) (τ : AutC) :
    ∃ σ : AutC, σ ζ = ζ ∧ σ (b*u) = τ (b*u) := by
  have co : p.Coprime 8 := by
    have h : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := Nat.odd_iff.mp ho
      omega)).symm
    exact h.pow_right 3
  obtain ⟨σ,hσ,hs⟩ := prime_independent hp hz (Nat.mul_pos (by decide : 0<8) hn)
    (co.mul_right hc) τ
  let w := Complex.exp (2 * Real.pi * Complex.I / (↑(8:ℕ) : ℂ))
  have hw : IsPrimitiveRoot w 8 := Complex.isPrimitiveRoot_exp _ (by decide : (8:ℕ) ≠ 0)
  have h4 : w^4 = -1 := by
    have h : (w^4)^2 = 1 := by rw [← pow_mul]; exact hw.pow_eq_one
    rcases sq_eq_one_iff.mp h with h|h
    · exact ((by decide : ¬ (8:ℕ) ∣ 4) (hw.dvd_of_pow_eq_one 4 h)).elim
    · exact h
  have he : (w-w^3)^2 = b^2 := by rw [hb]; linear_combination (w^2-2) * h4
  have hw' := hs w (by rw [pow_mul,hw.pow_eq_one,one_pow])
  have he' : σ b = τ b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with h|h <;>
      rw [h] <;> simp only [map_neg,map_sub,map_pow,hw']
  refine ⟨σ,hσ,?_⟩
  rw [map_mul,map_mul,he',hs u (by rw [Nat.mul_comm,pow_mul,hu,one_pow])]

/-- For a phase of order p*d with p dividing d, a square of an
automorphism acts trivially on √2 and nontrivially on the phase. -/
theorem high_rotation (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) {d : ℕ} (hd : 0 < d) (hdp : p ∣ d)
    (hu : IsPrimitiveRoot u (d*p)) :
    ∃ σ : AutC, σ ζ = ζ ∧ ∃ v : ℂ, IsPrimitiveRoot v p ∧ σ (b*u) = v * (b*u) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have cm : (d+1).Coprime d := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (d+1) d) (Nat.gcd_dvd_right (d+1) d)
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.dvd_one.mp h
  have cp : (d+1).Coprime p := cm.of_dvd_right hdp
  obtain ⟨τ,hτ⟩ := aut_power_root (Nat.mul_pos hd hp.pos) (cm.mul_right cp)
  have hv : IsPrimitiveRoot (u^d) p := by
    constructor
    · rw [← pow_mul,hu.pow_eq_one]
    · intro m hm
      rw [← pow_mul] at hm
      exact (Nat.dvd_of_mul_dvd_mul_left hd (hu.dvd_of_pow_eq_one _ hm))
  have fix (x : ℂ) (h : x^p = 1) : τ x = x := by
    rw [hτ x (by rw [Nat.mul_comm,pow_mul,h,one_pow]),pow_succ]
    obtain ⟨j,hj⟩ := hdp
    rw [hj,pow_mul,h,one_pow,one_mul]
  have h2 : (2:ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ho; omega)
  refine ⟨τ.trans τ,?_,(u^d)^2,hv.pow_of_coprime 2 h2,?_⟩
  · change τ (τ ζ) = ζ
    rw [fix ζ hz.pow_eq_one,fix ζ hz.pow_eq_one]
  · have hb' : τ (τ b) = b := by
      rcases sqrt_sign hb τ with h|h <;> simp only [h,map_neg,neg_neg]
    have hi : τ u = u^d * u := by rw [hτ u hu.pow_eq_one,pow_succ]
    change τ (τ (b*u)) = _
    rw [map_mul,map_mul,hb',hi,map_mul,fix _ hv.pow_eq_one,hi]
    ring

theorem average_high_zero (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) {d : ℕ} (hd : 0 < d) (hdp : p ∣ d)
    (hu : IsPrimitiveRoot u (d*p)) (huN : u^N = 1) (A : OrbitAverage N b ζ)
    {r : ℕ} (hr : ¬ p ∣ r) : A.F ((b*u)⁻¹^r) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨σ,hσ,v,hv,he⟩ := high_rotation hp ho hz hb hd hdp hu
  have eq := A.inv _ ⟨u,huN,rfl⟩ r σ hσ
  have hf (τ : AutC) (hτ : τ ζ = ζ) : τ (v⁻¹^r) = v⁻¹^r := by
    obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one hv.pow_eq_one
    rw [← hj,map_pow,map_inv₀,map_pow,hτ]
  rw [he,mul_inv,mul_pow,A.mul _ hf] at eq
  apply (mul_eq_zero.mp (show (v⁻¹^r - 1)*A.F ((b*u)⁻¹^r) = 0 by
    rw [sub_mul,one_mul,eq,sub_self])).resolve_left
  apply sub_ne_zero.mpr
  intro h
  rw [inv_pow,inv_eq_one] at h
  exact hr (hv.dvd_of_pow_eq_one _ h)

#print axioms phase_lift
#print axioms high_rotation
#print axioms average_high_zero
end BBP.Prime13
end

-- PadicProduct.lean
/-! Reduction of integer-exponent relations with rational value. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial
set_option maxHeartbeats 2500000
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type} [Fintype ι]

theorem clear_scalar (σ : R →+* ℂ) (hσ : Function.Injective σ)
    (f : R →+* S) (g : ZMod p →+* S) (A B : R)
    (hB : IsUnit (f B)) (c : ℚ) (h : σ A = c * σ B) :
    ∃ k : ZMod p, f A = g k * f B := by
  cases subsingleton_or_nontrivial S with
  | inl hs => exact ⟨0,Subsingleton.elim _ _⟩
  | inr hs =>
    have he : (c.den:R)*A = (c.num:R)*B := by
      apply hσ
      rw [_root_.map_mul,_root_.map_mul,_root_.map_natCast,_root_.map_intCast,h,Rat.cast_def]
      have hd : (c.den:ℂ) ≠ 0 := by exact_mod_cast c.den_ne_zero
      field_simp
    have hf : g c.den * f A = g c.num * f B := by
      simpa only [_root_.map_mul,_root_.map_natCast,_root_.map_intCast] using congrArg f he
    have hd : (c.den:ZMod p) ≠ 0 := by
      intro h0
      have hh : (c.num:ZMod p) = 0 := by
        rw [h0,_root_.map_zero,zero_mul] at hf
        apply g.injective
        rw [_root_.map_zero]
        obtain ⟨u,hu⟩ := hB
        rw [← hu] at hf
        simpa [mul_assoc] using congrArg (fun z : S => z * (↑u⁻¹ : S)) hf.symm
      have h₁ : p ∣ c.num.natAbs := by
        have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
        have hv := Int.natAbs_dvd_natAbs.mpr hh'
        simpa using hv
      have h₂ := (CharP.cast_eq_zero_iff (ZMod p) p c.den).mp h0
      have hp1 : p ∣ 1 := by simpa [c.reduced.gcd_eq_one] using Nat.dvd_gcd h₁ h₂
      exact hp.out.ne_one (Nat.eq_one_of_dvd_one hp1)
    refine ⟨(c.den:ZMod p)⁻¹ * c.num,?_⟩
    rw [_root_.map_mul,mul_assoc,← hf,← mul_assoc,← _root_.map_mul,
      inv_mul_cancel₀ hd,_root_.map_one,one_mul]

private theorem clear_exponents (a : ℂ) (ha : a ≠ 0) (e : ℤ) :
    a^e.toNat = a^e * a^(-e).toNat := by
  rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ ha]
  congr 1
  omega

theorem reduce_scalar_product (σ : R →+* ℂ) (hσ : Function.Injective σ)
    (f : R →+* S) (g : (ZMod p)[X] →+* S)
    (q : ι → R) (e : ι → ℤ) (P : ι → (ZMod p)[X]) (d : ι → ZMod p)
    (hn : ∀ i, σ (q i) ≠ 0) (hu : ∀ i, IsUnit (g (P i)))
    (hd : ∀ i, d i ≠ 0) (hf : ∀ i, f (q i) = g (C (d i)) * g (P i))
    (c : ℚ) (hc : ∏ i, σ (q i)^e i = c) :
    ∃ k : ZMod p, unitRelation g P e k := by
  let A (v : ι → ℤ) := ∏ i, q i ^ (v i).toNat
  let D (v : ι → ℤ) := ∏ i, d i ^ (v i).toNat
  let L (v : ι → ℤ) := ∏ i, g (P i) ^ (v i).toNat
  let G : ZMod p →+* S := g.comp C
  have ha (v) : f (A v) = G (D v) * L v := by
    simp only [A,G,D,L,_root_.map_prod,_root_.map_pow,hf,mul_pow,Finset.prod_mul_distrib,
      RingHom.comp_apply]
  have dz (v) : D v ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hd i))
  have hb : IsUnit (f (A (-e))) := by
    rw [ha]
    refine ((isUnit_iff_ne_zero.mpr (dz _)).map G).mul ?_
    classical
    unfold L
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact isUnit_one
    | @insert i s hi ih => rw [Finset.prod_insert hi];exact ((hu i).pow _).mul ih
  have he : σ (A e) = c * σ (A (-e)) := by
    simp only [A,_root_.map_prod,_root_.map_pow,Pi.neg_apply]
    rw [← hc,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => clear_exponents _ (hn i) _)
  obtain ⟨k,hk⟩ := clear_scalar σ hσ f G _ _ hb c he
  rw [ha,ha] at hk
  refine ⟨(D e)⁻¹ * (k * D (-e)),hu,?_⟩
  change L e = G _ * L (-e)
  rw [_root_.map_mul,_root_.map_mul,mul_assoc,mul_assoc,← hk,← mul_assoc,
    ← _root_.map_mul,inv_mul_cancel₀ (dz e),_root_.map_one,one_mul]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.clear_scalar
#print axioms BBP.Prime13.Padic.reduce_scalar_product
end

-- PadicNorm.lean
/-! The odd norm controls the image in the residue field. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable {p : ℕ} [hp : Fact p.Prime] {x : ℂ}

theorem map_eval {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : R) (P : ℤ[X]) : f (aeval w P) = aeval (f w) P := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => rw [_root_.map_add,_root_.map_add,hA,hB,_root_.map_add]
  | monomial n z => simp [← C_mul_X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem conj_int (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (h : 0 < p)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (z : Order x) : IsIntegral (Order x) (σ (z:ℂ)) := by
  have hi : IsIntegral (Order x) (σ x) := by
    apply IsIntegral.of_pow h
    have he : σ x ^ p = algebraMap (Order x) ℂ ((point x)^p) := by
      rw [_root_.map_pow]
      change σ x ^ p = x^p
      rw [← _root_.map_pow,hx,map_inv₀,_root_.map_pow,map_ofNat]
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨P,hP⟩ := z.property
  rw [← hP]
  clear hP
  induction P using Polynomial.induction_on' with
  | add A B hA hB => rw [_root_.map_add,_root_.map_add];exact hA.add hB
  | monomial n a =>
    simp [← C_mul_X_pow_eq_monomial]
    exact (isIntegral_intCast a).mul (hi.pow n)

theorem norm_residue (h3 : 3 ≤ p) (j : Order x →+* ZMod p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (z : Order x)
    (N : ℤ) (s : ℤ) (hn : ¬ (p:ℤ) ∣ N)
    (he : (∏ i, σ i (z:ℂ)) = (N:ℂ) * (2:ℂ)^s) : j z ≠ 0 := by
  classical
  intro hz
  let R := Order x
  let A := integralClosure R ℂ
  let I := RingHom.ker j
  let π : A →ₐ[R] ℂ := A.val
  have inj : Function.Injective π := fun _ _ ha => Subtype.ext ha
  have : I.IsPrime := RingHom.ker_isPrime j
  obtain ⟨Q,_,_,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal A)
    (by
      intro w hw
      have h : (w:ℂ) = 0 := by
        have hh := congrArg π (show algebraMap R A w = 0 from hw)
        rw [_root_.map_zero] at hh
        exact hh
      have h' : w = 0 := Subtype.ext h
      exact h'.symm ▸ I.zero_mem)
  have mem (w : R) : algebraMap R A w ∈ Q ↔ j w = 0 := by
    change w ∈ Ideal.under R Q ↔ _
    rw [hq]
    rfl
  let k : Fin p := ⟨0,hp.out.pos⟩
  let τ := fun i => (σ i).trans (σ k).symm
  let Y : Fin p → A := fun i => ⟨_,conj_int hx hp.out.pos (τ i) z⟩
  have hy (i) : π (Y i) = (σ k).symm (σ i (z:ℂ)) := rfl
  have hk : Y k = algebraMap R A z := by
    apply inj
    rw [hy,AlgEquiv.symm_apply_apply]
    rfl
  have hmem : (∏ i, Y i) ∈ Q := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),hk]
    exact Q.mul_mem_left _ ((mem z).mpr hz)
  have hprod : π (∏ i, Y i) = (N:ℂ) * (2:ℂ)^s := by
    simp only [_root_.map_prod,hy]
    rw [← _root_.map_prod,he,_root_.map_mul,_root_.map_intCast,map_zpow₀,map_ofNat]
  have hnum : (∏ i, Y i) * 2^(-s).toNat = algebraMap R A ((N:R)*2^s.toNat) := by
    apply inj
    rw [_root_.map_mul,hprod,_root_.map_pow,map_ofNat,_root_.map_mul,_root_.map_intCast,
      _root_.map_pow,map_ofNat,_root_.map_mul,_root_.map_intCast,_root_.map_pow,map_ofNat,
      mul_assoc,← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),
      show s + ((-s).toNat:ℤ) = (s.toNat:ℤ) by omega,zpow_natCast]
  have hv := Q.mul_mem_right (2^(-s).toNat) hmem
  rw [hnum,mem,_root_.map_mul,_root_.map_intCast,_root_.map_pow,map_ofNat] at hv
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have h' := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    omega
  exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ h2)))

variable {S : Type*} [CommRing S] [CharP S p]

theorem frobenius_order (f : Order x →+* S) (j : Order x →+* ZMod p)
    (g : ZMod p →+* S) (h : f (point x)^p = g (j (point x))) (z : Order x) :
    f z ^ p = g (j z) := by
  obtain ⟨P,hP⟩ := z.property
  have he : z = aeval (point x) P := by
    apply Subtype.ext
    change (z:ℂ) = (Order x).val.toRingHom (aeval (point x) P)
    rw [map_eval]
    exact hP.symm
  rw [he,← frobenius_def]
  have hh := h
  rw [← frobenius_def] at hh
  simp only [map_eval,hh]

theorem unit_of_residue (f : Order x →+* S) (j : Order x →+* ZMod p)
    (g : ZMod p →+* S) (h : f (point x)^p = g (j (point x))) (z : Order x)
    (hz : j z ≠ 0) : IsUnit (f z) := by
  have hu : IsUnit (f z ^ p) := by
    rw [frobenius_order f j g h]
    exact (isUnit_iff_ne_zero.mpr hz).map g
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  rw [show f z ^ p = f z * f z ^ k from congrArg (f z ^ ·) hk |>.trans (pow_succ' _ _)] at hu
  exact isUnit_of_mul_isUnit_left hu

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.norm_residue
#print axioms BBP.Prime13.Padic.unit_of_residue
end

-- PadicMaps.lean
/-! Choice of the lift and simultaneous reduction maps. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {p : ℕ} [hp : Fact p.Prime] {x ζ : ℂ}

theorem valid_lift (h3 : 3 ≤ p) : ∃ b : ℤ, Valid p b := by
  let D : ℕ := 2^((p+1)/2)
  let M : ℕ := p^2
  have hm : 1 < (M:ℤ) := by
    have hm' : 1 < M := one_lt_pow₀ (by omega : 1 < p) (by decide : 2 ≠ 0)
    exact_mod_cast hm'
  have hc : D.Coprime M := by
    have h2 : Nat.Coprime p 2 := hp.out.coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    exact (h2.symm.pow_left _).pow_right _
  let b := Nat.gcdA D M % (M:ℤ)
  have hD := Nat.gcd_eq_gcd_ab D M
  rw [hc.gcd_eq_one,Nat.cast_one] at hD
  have he : (D:ℤ)*b = 1 + (M:ℤ)*(-Nat.gcdB D M - (D:ℤ)*(Nat.gcdA D M / M)) := by
    unfold b
    have hv := Int.emod_add_mul_ediv (Nat.gcdA D M) (M:ℤ)
    linear_combination (D:ℤ) * hv - hD
  have hv : (D * b) % (M:ℤ) = 1 := by
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by decide) hm]
  have hl : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have ht : b < M := Int.emod_lt_of_pos _ (by omega)
  exact ⟨b,hl,by simpa [M] using ht,by simpa [D,M] using hv⟩

omit [Fact p.Prime] in
theorem lift_equation (b : ℤ) (hb : Valid p b) :
    ∃ k : ℤ, 1 = 2^((p+1)/2) * b + (p:ℤ)^2 * k := by
  let D : ℤ := 2^((p+1)/2)
  refine ⟨-(D*b / (p:ℤ)^2),?_⟩
  have h := Int.emod_add_mul_ediv (D*b) ((p:ℤ)^2)
  rw [hb.2.2] at h
  linear_combination h

omit [Fact p.Prime] in
theorem precise_lift (b : ℤ) (hb : Valid p b)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) :
    (p : Order x) ^ 2 ∣ point x ^ p - (b : Order x) := by
  obtain ⟨k,hk⟩ := lift_equation b hb
  refine ⟨point x ^ p * k,?_⟩
  have hc : 1 = (2:ℂ)^((p+1)/2) * b + (p:ℂ)^2 * k := by exact_mod_cast hk
  have he : (2:ℂ)^((p+1)/2)*x^p = 1 := by rw [hx]; exact mul_inv_cancel₀ (by positivity)
  apply (show Function.Injective (Order x).val from fun _ _ h => Subtype.ext h)
  simp only [_root_.map_sub,_root_.map_mul,_root_.map_pow,_root_.map_intCast,_root_.map_natCast]
  change x^p - b = (p:ℂ)^2 * (x^p * k)
  linear_combination x^p * hc + (b:ℂ) * he

theorem maps {S : Type*} [CommRing S] (g : (ZMod p)[X] →+* S)
    (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hr : conj x = x)
    (b : ℤ) (hb : Valid p b) (h : g ((X - C (b : ZMod p)) ^ p) = 0) :
    ∃ (f : Order x →+* S) (j : Order x →+* ZMod p),
      f (point x) = g X ∧ j (point x) = b ∧
      f (point x) ^ p = (g.comp C) (j (point x)) := by
  obtain ⟨k,hk⟩ := lift_equation b hb
  have he : (2:ZMod p)^((p+1)/2) * b = 1 := by
    have he := congrArg (Int.castRingHom (ZMod p)) hk
    simpa [CharP.cast_eq_zero (ZMod p) p] using he.symm
  have hw : g X ^ p = g (C (b:ZMod p)) := by
    rw [local_modulus,_root_.map_sub,_root_.map_pow,sub_eq_zero] at h
    exact h
  obtain ⟨j,hj⟩ := reduce_order (b:ZMod p) ho hz hx hr (by rw [ZMod.pow_card,he])
  obtain ⟨f,hf⟩ := reduce_order (g X) ho hz hx hr (by
    rw [hw]
    simpa only [_root_.map_mul,_root_.map_pow,map_ofNat,_root_.map_one,RingHom.comp_apply] using congrArg (g.comp C) he)
  exact ⟨f,j,hf,hj,by rw [hf,hj];exact hw⟩

theorem eval_reduce {S : Type*} [CommRing S] (g : (ZMod p)[X] →+* S)
    (f : Order x →+* S) (hf : f (point x) = g X) (P : ℤ[X]) :
    f (aeval (point x) P) = g (P.map (Int.castRingHom (ZMod p))) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
    rw [_root_.map_add,_root_.map_add,hA,hB,Polynomial.map_add,_root_.map_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial,hf]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.valid_lift
#print axioms BBP.Prime13.Padic.precise_lift
#print axioms BBP.Prime13.Padic.maps
#print axioms BBP.Prime13.Padic.eval_reduce
end

-- ConstructPolynomial.lean
/-! Rational fixed points and reciprocal orbit polynomials. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2000000

theorem rational_of_all_fixed {x : ℂ} (hx : IsAlgebraic ℚ x)
    (hf : ∀ σ : AutC, σ x = x) : ∃ q : ℚ, x = q := by
  classical
  have hi := hx.isIntegral
  let P := minpoly ℚ x
  have he : P.aroots ℂ = {x} := by
    have hs : (P.map (algebraMap ℚ ℂ)).Separable :=
      (minpoly.irreducible hi).separable.map
    apply (Multiset.Nodup.ext (nodup_roots hs) (Multiset.nodup_singleton x)).mpr
    intro y
    rw [Multiset.mem_singleton,mem_aroots]
    constructor
    · intro h
      obtain ⟨σ,hσ⟩ := BBP.Stage.roots_conjugate (minpoly.monic hi)
        (minpoly.irreducible hi) (minpoly.aeval ℚ x) h.2
      exact hσ.symm.trans (hf σ)
    · rintro rfl
      exact ⟨minpoly.ne_zero hi,minpoly.aeval ℚ _⟩
  have hd : P.natDegree = 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), (IsAlgClosed.splits _).natDegree_eq_card_roots]
    change (P.aroots ℂ).card = 1
    rw [he,Multiset.card_singleton]
  obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp hd
  exact ⟨q,by rw [← hq]; simp⟩

theorem reciprocal_orbit {β : ℂ} (hb : IsAlgebraic ℚ β) (F : OrbitFactor β) :
    ∃ P : ℚ[X], ∀ u : ℂ, u ≠ 0 →
      aeval u P = ∏ y ∈ F.points, (1 - y*u) := by
  classical
  let G := F.poly.map (algebraMap ℤ ℂ)
  have hsep : G.Separable := by
    have h := (minpoly.irreducible hb.isIntegral).separable.of_dvd F.minimal
    unfold G
    rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map]
    exact h.map
  have hp : F.points.val = G.roots := by
    unfold OrbitFactor.points
    rw [aroots_def,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  let d := F.points.card
  have hd : G.natDegree = d := by
    rw [(IsAlgClosed.splits G).natDegree_eq_card_roots,← hp]
    rfl
  let c := F.poly.leadingCoeff
  have hcn : (c:ℂ) ≠ 0 := by
    exact_mod_cast (leadingCoeff_ne_zero.mpr F.prim.ne_zero)
  have he (t : ℂ) : G.eval t = (c:ℂ) * ∏ y ∈ F.points, (t-y) := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots]
    unfold G
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    change _ * (G.roots.map (fun y => t-y)).prod = _ * (F.points.val.map (fun y => t-y)).prod
    rw [hp]
    simp [c]
  let P : ℚ[X] := ∑ i ∈ Finset.range (d+1), C ((F.poly.coeff i:ℚ) / c) * X^(d-i)
  refine ⟨P,?_⟩
  intro u hu
  have h1 : aeval u P * c = G.eval u⁻¹ * u^d := by
    rw [eval_eq_sum_range' (show G.natDegree < d+1 by omega)]
    simp only [P,_root_.map_sum,_root_.map_mul,_root_.map_pow,aeval_C,aeval_X,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq : G.coeff i = (F.poly.coeff i:ℂ) := by simp [G,coeff_map]
    have hh : u^(d-i) = u^d / u^i := by
      rw [eq_div_iff (pow_ne_zero i hu),← pow_add,Nat.sub_add_cancel hi']
    rw [hq,inv_pow,hh]
    change (((F.poly.coeff i:ℚ) / c : ℚ) : ℂ) * _ * _ = _
    push_cast
    field_simp
  apply mul_right_cancel₀ hcn
  rw [h1,he,mul_assoc]
  have h2 : (∏ y ∈ F.points, (u⁻¹-y)) * u^d = ∏ y ∈ F.points, (1-y*u) := by
    rw [show u^d = ∏ _y ∈ F.points, u by rw [Finset.prod_const]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro y _
    rw [sub_mul,inv_mul_cancel₀ hu]
  rw [h2,mul_comm]

#print axioms rational_of_all_fixed
#print axioms reciprocal_orbit
end BBP.Prime13
end

-- ConstructPhase.lean
/-! The reduced phase set and its rational Galois orbits. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {p N : ℕ} {b z ζ y v : ℂ}

def ReducedPhase (p N : ℕ) (b y : ℂ) : Prop :=
  ∃ u : ℂ, u^N = 1 ∧ y = b*u ∧ ∃ n : ℕ, 0 < n ∧ p.Coprime n ∧ u^n = 1

theorem ReducedPhase.alg (hy : ReducedPhase p N b y) (hb : b^2 = 2) :
    IsAlgebraic ℚ y := by
  obtain ⟨u,_,rfl,n,hn,_,hu⟩ := hy
  have hb' : IsAlgebraic ℚ b := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [hb]
    exact ⟨X-C 2,(monic_X_sub_C (2:ℚ)).ne_zero,by simp⟩
  refine hb'.mul (IsAlgebraic.of_pow hn ?_)
  rw [hu]
  exact isAlgebraic_one

theorem ReducedPhase.order (hy : ReducedPhase p N b y) (hb : b^2 = 2) :
    ∃ n : ℕ, 0 < n ∧ p.Coprime n ∧ IsPrimitiveRoot (y^2/2) n := by
  obtain ⟨u,_,rfl,n,hn,hc,hu⟩ := hy
  have he : ((b*u)^2/2)^n = 1 := by
    rw [mul_pow,hb,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
      ← pow_mul,Nat.mul_comm,pow_mul,hu,one_pow]
  have hd := orderOf_dvd_of_pow_eq_one he
  exact ⟨_,Nat.pos_of_dvd_of_pos hd hn,hc.of_dvd_right hd,
    pow_orderOf_eq_one _,fun _ h => orderOf_dvd_of_pow_eq_one h⟩

theorem ReducedPhase.mapped (hy : ReducedPhase p N b y) (ho : Odd p) (hN : Even N) (hb : b^2 = 2)
    (σ : AutC) : ReducedPhase p N b (σ y) := by
  obtain ⟨u,hu,rfl,n,hn,hc,he⟩ := hy
  have hu' : (σ u)^N = 1 := by rw [← map_pow,hu,map_one]
  have he' : (σ u)^n = 1 := by rw [← map_pow,he,map_one]
  rw [map_mul]
  rcases sqrt_sign hb σ with hs|hs
  · rw [hs]
    exact ⟨_,hu',rfl,n,hn,hc,he'⟩
  · rw [hs]
    have h : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := Nat.odd_iff.mp ho
      omega)).symm
    refine ⟨-σ u,by rw [hN.neg_pow,hu'],by ring,2*n,by omega,h.mul_right hc,?_⟩
    rw [pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul,he',one_pow]

theorem reduced_unique (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hy : ReducedPhase p N b y) (hv : ReducedPhase p N b v)
    {i j : Fin p} (he : ζ^i.val * y = ζ^j.val * v) : i = j ∧ y = v := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,_,rfl,n,hn,cn,hu⟩ := hy
  obtain ⟨w,_,rfl,m,hm,cm,hw⟩ := hv
  have b0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have e : ζ^i.val*u = ζ^j.val*w := by
    apply mul_left_cancel₀ b0
    rw [mul_left_comm b,mul_left_comm b (ζ^j.val),he]
  have h1 : u^(n*m) = 1 := by rw [pow_mul,hu,one_pow]
  have h2 : w^(n*m) = 1 := by rw [Nat.mul_comm,pow_mul,hw,one_pow]
  have h := congrArg (fun a : ℂ => a^(n*m)) e
  rw [mul_pow,mul_pow,h1,h2,mul_one,mul_one,← pow_mul,← pow_mul,
    Nat.mul_comm i.val,Nat.mul_comm j.val,pow_mul ζ (n*m) i.val,pow_mul ζ (n*m) j.val] at h
  have hij := Fin.ext ((hz.pow_of_coprime _ (cn.mul_right cm).symm).pow_inj i.isLt j.isLt h)
  subst j
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ (hz.ne_zero hp.ne_zero)) he⟩

theorem phase_split (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (hN : 0 < N) (hd : p ∣ N) (hy : Phase b N y) :
    (∃ (i : Fin p) (v : ℂ), ReducedPhase p N b v ∧ y = ζ^i.val * v) ∨
    (∃ u : ℂ, u^N = 1 ∧ y = b*u ∧ ∃ d : ℕ, 0 < d ∧ p ∣ d ∧ IsPrimitiveRoot u (d*p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,hu,rfl⟩ := hy
  have hn := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hu) hN
  have hi : IsPrimitiveRoot u (orderOf u) :=
    ⟨pow_orderOf_eq_one _,fun _ h => orderOf_dvd_of_pow_eq_one h⟩
  by_cases h : p ∣ orderOf u
  · obtain ⟨d,he⟩ := h
    rw [he,Nat.mul_comm p] at hi
    have hd' : 0 < d := by by_contra! h; rw [he,show d = 0 by omega,mul_zero] at hn; omega
    by_cases hh : p ∣ d
    · exact Or.inr ⟨_,hu,rfl,d,hd',hh,hi⟩
    · have hc := hp.coprime_iff_not_dvd.mpr hh
      have hu' : (u^d)^p = 1 := by rw [← pow_mul,hi.pow_eq_one]
      obtain ⟨i,hii,hj⟩ := (hz.pow_of_coprime d hc.symm).eq_pow_of_pow_eq_one hu'
      have nz := pow_ne_zero i (hz.ne_zero hp.ne_zero)
      left
      refine ⟨⟨i,hii⟩,b*(u/ζ^i),⟨u/ζ^i,?_,rfl,d,hd',hc,?_⟩,?_⟩
      · rw [div_pow,hu,← pow_mul,Nat.mul_comm,pow_mul,(hz.pow_eq_one_iff_dvd _).mpr hd,one_pow,div_one]
      · rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul,hj,div_self]
        intro h0
        rw [h0,zero_pow hp.ne_zero] at hu'
        exact zero_ne_one hu'
      · change b*u = ζ^i * (b*(u/ζ^i))
        rw [mul_left_comm,mul_div_cancel₀ _ nz]
  · exact Or.inl ⟨⟨0,hp.pos⟩,_,⟨u,hu,rfl,_,hn,hp.coprime_iff_not_dvd.mpr h,hi.pow_eq_one⟩,
      by simp⟩

def conjClass (y : ℂ) : Set ℂ := {v | ∃ σ : AutC, σ y = v}

theorem conj_eq {y v : ℂ} : conjClass y = conjClass v ↔ ∃ σ : AutC, σ y = v := by
  constructor
  · intro h
    change v ∈ conjClass y
    rw [h]
    exact ⟨1,rfl⟩
  · rintro ⟨σ,rfl⟩
    ext a
    constructor
    · rintro ⟨τ,rfl⟩
      exact ⟨σ.symm.trans τ,by change τ (σ.symm (σ y)) = _; rw [σ.symm_apply_apply]⟩
    · rintro ⟨τ,rfl⟩
      exact ⟨σ.trans τ,rfl⟩

theorem phase_representatives (p : ℕ) (b : ℂ) (hN : 0 < N) (hz : IsPrimitiveRoot z N) :
    ∃ (k : ℕ) (β : Fin k → ℂ), (∀ i, ReducedPhase p N b (β i)) ∧
      (∀ i j, (∃ σ : AutC, σ (β i) = β j) → i = j) ∧
      (∀ y : ℂ, ReducedPhase p N b y → ∃ i : Fin k, ∃ σ : AutC, σ (β i) = y) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let U := ((Finset.univ : Finset (Fin N)).image (fun i => b*z^i.val)).filter (ReducedPhase p N b)
  have mem (y : ℂ) : y ∈ U ↔ ReducedPhase p N b y := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨u,hu,rfl,_⟩ := h
    obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hu
    exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩
  let S := U.image conjClass
  let e : Fin (Fintype.card ↥S) ≃ ↥S := (Fintype.equivFin ↥S).symm
  have sel (i : Fin (Fintype.card ↥S)) : ∃ y ∈ U, conjClass y = (e i).val :=
    Finset.mem_image.mp (e i).property
  choose β hβ hβ' using sel
  refine ⟨_,β,fun i => (mem _).mp (hβ i),?_,?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hβ',← hβ']
    exact conj_eq.mpr h
  · intro y hy
    let s : ↥S := ⟨conjClass y,Finset.mem_image.mpr ⟨y,(mem _).mpr hy,rfl⟩⟩
    refine ⟨e.symm s,conj_eq.mp ?_⟩
    rw [hβ',e.apply_symm_apply]

#print axioms ReducedPhase.order
#print axioms reduced_unique
#print axioms phase_split
#print axioms phase_representatives
end BBP.Prime13
end

-- ConstructWeights.lean
/-! Normalization of the supported weights followed by the orbit trace. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial BBP.Coordinates
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {p a N : ℕ} {b z ζ y v x R : ℂ} {A : ℕ → ℚ}

def traceCoeff (p N : ℕ) (A : ℕ → ℚ) (r : ℕ) : ℚ :=
  -(A r / (N:ℚ)) * 2^(((p+1)/2*r)/p)

def tracedWeight (H : OrbitAverage N b ζ) (p : ℕ) (A : ℕ → ℚ) (y : ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 N, (traceCoeff p N A r : ℂ) * H.F (y⁻¹^r)

theorem support_residue [NeZero p] {r : ℕ} (h : (r:ZMod p) = 2*a) :
    r%p = (2*a)%p := by
  have h' : (r:ZMod p) = ((2*a : ℕ):ZMod p) := by push_cast; exact h
  have hh := congrArg ZMod.val h'
  rwa [ZMod.val_natCast,ZMod.val_natCast] at hh

theorem normalized_offset (hp : p.Prime) (ho : Odd p) (ha : a < p)
    {r : ℕ} (h : (r:ZMod p) = 2*a)
    (hr : R^(2*p) = 2) (h0 : R ≠ 0) (hx : x⁻¹ = R^(p+1)) :
    (x⁻¹)^r / R^(2*a) = 2^(((p+1)/2*r)/p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let s := (p+1)/2
  have h2 : 2*s = p+1 := by unfold s; have := Nat.odd_iff.mp ho; omega
  have he : ((s*r:ℕ) : ZMod p) = a := by
    have hs : 2 * (s:ZMod p) = 1 := by
      have hx' := congrArg (fun n : ℕ => (n:ZMod p)) h2
      simpa using hx'
    rw [Nat.cast_mul,h,← mul_assoc,mul_comm (s:ZMod p),hs,one_mul]
  have em := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ha] at em
  have hm : (p+1)*r = 2*p*(s*r/p)+2*a := by
    calc
      _ = 2*(s*r) := by rw [← h2,mul_assoc]
      _ = _ := by
        have hi := Nat.mod_add_div (s*r) p
        rw [em] at hi
        rw [mul_assoc 2 p]
        exact (congrArg (2*·) hi).symm.trans (by ring)
  rw [hx,← pow_mul,hm,pow_add,pow_mul,hr,mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]

theorem normalize_weight (hp : p.Prime) (ho : Odd p) (ha : a < p)
    (hA : OnResidue p N (2*a) A) (H : OrbitAverage N b ζ)
    (hr : R^(2*p) = 2) (h0 : R ≠ 0) (hx : x⁻¹ = R^(p+1)) (y : ℂ) :
    H.F (rawWeight N A (y*x) / R^(2*a)) = tracedWeight H p A y := by
  rw [rawWeight,Finset.sum_div,map_sum,tracedWeight]
  refine Finset.sum_congr rfl ?_
  intro r hr'
  by_cases h : A r = 0
  · simp [h,traceCoeff]
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr'
  have hq := normalized_offset hp ho ha (hA _ hl hu h) hr h0 hx
  have he : (((-(A r / (N:ℚ)) : ℚ):ℂ) * ((y*x)⁻¹)^r / R^(2*a)) =
      (traceCoeff p N A r : ℂ) * (y⁻¹)^r := by
    unfold traceCoeff
    rw [mul_inv,mul_pow,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,← hq]
    ring
  rw [he,H.mul _ (fun τ _ => map_ratCast τ _)]

theorem weight_invariant (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hy : ReducedPhase p N b y)
    (H : OrbitAverage N b ζ) (r : ℕ) (τ : AutC) :
    H.F ((τ y)⁻¹^r) = H.F (y⁻¹^r) := by
  obtain ⟨u,hu,rfl,n,hn,hc,he⟩ := hy
  obtain ⟨σ,hσ,hs⟩ := phase_lift hp ho hz hb hn hc he τ
  rw [← hs]
  exact H.inv _ ⟨u,hu,rfl⟩ r σ hσ

theorem weight_rational (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hy : ReducedPhase p N b y) (H : OrbitAverage N b ζ) (A : ℕ → ℚ) :
    ∃ c : ℚ, tracedWeight H p A y = c := by
  have h (r : ℕ) : ∃ q : ℚ, H.F (y⁻¹^r) = q := by
    apply rational_of_all_fixed (H.alg _ ((hy.alg hb).inv.pow r))
    intro σ
    have hph : Phase b N y := by
      obtain ⟨u,hu,he,_⟩ := hy
      exact ⟨u,hu,he⟩
    rw [H.commute _ hph,weight_invariant hp ho hz hb hy H r σ]
  choose q hq using h
  refine ⟨∑ r ∈ Finset.Icc 1 N, traceCoeff p N A r * q r,?_⟩
  simp only [tracedWeight,hq,Rat.cast_sum,Rat.cast_mul]

theorem weight_translate (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hy : ReducedPhase p N b y) (H : OrbitAverage N b ζ)
    (hA : OnResidue p N (2*a) A) (τ : AutC) (j : ℕ) :
    tracedWeight H p A (ζ^j * τ y) = ((ζ^(2*a))⁻¹)^j * tracedWeight H p A y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [tracedWeight,tracedWeight,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  by_cases h : A r = 0
  · simp [h,traceCoeff]
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
  have he : ζ^r = ζ^(2*a) := by
    rw [BBP.Analytic.reduceExponent hz r,BBP.Analytic.reduceExponent hz (2*a),
      support_residue (hA _ hl hu h)]
  have hi : (ζ^j)⁻¹^r = ((ζ^(2*a))⁻¹)^j := by
    rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul,he,inv_pow]
  rw [mul_inv,mul_pow,hi,H.mul _ (by intro σ hs; rw [map_pow,map_inv₀,map_pow,hs]),
    weight_invariant hp ho hz hb hy H r τ,mul_left_comm]

theorem weight_dichotomy (hp : p.Prime) (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (ha : 0 < a) (ha' : a < p) (hb : b^2 = 2)
    (hN : 0 < N) (hd : p ∣ N) (hy : Phase b N y) (H : OrbitAverage N b ζ)
    (hA : OnResidue p N (2*a) A) :
    (∃ (i : Fin p) (v : ℂ), ReducedPhase p N b v ∧ y = ζ^i.val * v) ∨
      tracedWeight H p A y = 0 := by
  rcases phase_split hp hz hN hd hy with h|⟨u,hu,rfl,d,hd',hdp,hi⟩
  · exact Or.inl h
  right
  apply Finset.sum_eq_zero
  intro r hr
  by_cases h : A r = 0
  · simp [h,traceCoeff]
  obtain ⟨hl,hm⟩ := Finset.mem_Icc.mp hr
  have hnd : ¬ p ∣ r := by
    intro hdiv
    have h' := hA _ hl hm h
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr hdiv] at h'
    have hd2 := (ZMod.natCast_eq_zero_iff (2*a) p).mp (by push_cast; exact h'.symm)
    have hc : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ho; omega)
    exact Nat.not_dvd_of_pos_of_lt ha ha' (hc.symm.dvd_of_dvd_mul_left hd2)
  rw [average_high_zero hp ho hz hb hd' hdp hi hu H hnd,mul_zero]

#print axioms normalized_offset
#print axioms normalize_weight
#print axioms weight_rational
#print axioms weight_translate
#print axioms weight_dichotomy
end BBP.Prime13
end

-- PadicNormalize.lean
/-! Treatment of the exceptional factor by a divided pth power. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {p : ℕ} [hp : Fact p.Prime] {x : ℂ}
  {S : Type*} [CommRing S] [Nontrivial S] [CharP S p]

theorem normalized_norm (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (z q : Order x)
    (N s : ℤ) (hn : (∏ i, σ i (z:ℂ)) = ((p:ℂ)*N) * (2:ℂ)^s)
    (he : z^p = (p:Order x) * q) :
    (∏ i, σ i (q:ℂ)) = ((N^p:ℤ):ℂ) * (2:ℂ)^(s*p) := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h : (z:ℂ)^p = (p:ℂ)*(q:ℂ) := by
    have ha := congrArg (Order x).val he
    rw [_root_.map_pow,_root_.map_mul,_root_.map_natCast] at ha
    exact ha
  have hv := congrArg (fun a : ℂ => a^p) hn
  rw [← Finset.prod_pow] at hv
  have hi (i) : σ i (z:ℂ) ^ p = (p:ℂ) * σ i (q:ℂ) := by
    rw [← _root_.map_pow,h,_root_.map_mul,_root_.map_natCast]
  simp only [hi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,mul_pow,mul_assoc] at hv
  rw [Int.cast_pow,zpow_mul,zpow_natCast]
  exact mul_left_cancel₀ (pow_ne_zero _ hp0) hv

theorem normalized_unit (h3 : 3 ≤ p) (g : (ZMod p)[X] →+* S)
    (f : Order x →+* S) (j : Order x →+* ZMod p)
    (hf : f (point x) = g X) (hj : f (point x)^p = (g.comp C) (j (point x)))
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹)
    (b : ℤ) (hb : Valid p b) (L : ℤ[X])
    (hL : C (p:ℤ) * L = (X - C b)^p - X^p + C b)
    (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (P : ℤ[X]) (N s : ℤ)
    (hn : (∏ i, σ i (aeval x P)) = (N:ℂ) * (2:ℂ)^s)
    (hdiv : (p:ℤ) ∣ N) (hex : ¬ (p:ℤ)^2 ∣ N) (hpP : (p:ℤ) ∣ P.eval b) :
    ∃ (q : Order x) (d : ZMod p), aeval x P ^ p = (p:ℂ)*(q:ℂ) ∧
      (q:ℂ) ≠ 0 ∧ d ≠ 0 ∧ IsUnit (g (L.map (Int.castRingHom (ZMod p)))) ∧
      f q = g (C d) * g (L.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨k,hk⟩ := hdiv
  have h₁ : ¬ (p:ℤ) ∣ k := by
    rintro ⟨t,ht⟩
    exact hex ⟨t,by rw [hk,ht,pow_two,mul_assoc]⟩
  have h₂ : ¬ (p:ℤ) ∣ k^p := fun h =>
    h₁ ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out) : Prime (p:ℤ)).dvd_of_dvd_pow h)
  obtain ⟨q,hq,hr⟩ := normalized_nonunit f _ b (precise_lift b hb hx) L P hL hpP
  have hi : (Order x).val.toRingHom (aeval (point x) P) = aeval x P := by
    rw [map_eval]
    rfl
  have hv := normalized_norm σ (aeval (point x) P) q k s (by
    change (∏ i, σ i ((Order x).val.toRingHom (aeval (point x) P))) = _
    simp only [hi]
    rw [hn,hk,Int.cast_mul,Int.cast_natCast]) hq
  have hjq := norm_residue h3 j hx σ q _ _ h₂ hv
  have hu := unit_of_residue f j (g.comp C) hj q hjq
  let d : ZMod p := ((derivative P).eval b : ℤ)
  have eq : f q = g (C d) * g (L.map (Int.castRingHom (ZMod p))) := by
    rw [hr,eval_reduce g f hf,mul_comm]
    simp [d]
  have hud : IsUnit (g (C d) * g (L.map (Int.castRingHom (ZMod p)))) := eq ▸ hu
  refine ⟨q,d,?_,?_,?_,isUnit_of_mul_isUnit_right hud,eq⟩
  · have hh := congrArg (Order x).val.toRingHom hq
    rw [_root_.map_pow,hi,_root_.map_mul,_root_.map_natCast] at hh
    exact hh
  · intro h0
    have hz : q = 0 := Subtype.ext h0
    exact hjq (by rw [hz,_root_.map_zero])
  · intro h0
    apply hu.ne_zero
    rw [eq,h0,_root_.map_zero,_root_.map_zero,zero_mul]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.normalized_norm
#print axioms BBP.Prime13.Padic.normalized_unit
end

-- PadicAssembly.lean
/-! From the relation over the real radical to the local quotient. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

variable {p : ℕ} [hp : Fact p.Prime] {x ζ : ℂ}
  {S : Type*} [CommRing S] [Nontrivial S] [CharP S p]
  {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem replace_one (Y Z : ι → ℂ) (e : ι → ℤ)
    (i : ι) (hi : Z i = 1) (h : ∀ j, j ≠ i → Z j ^ e j = Y j ^ e j)
    (q : ℂ) (u : ℤ) (hq : Y i ^ p = p*q) (hu : e i = p*u)
    (J : ℤ) (c : ℚ) (hc : (∏ j, Y j ^ e j) = c * x^J) (hp0 : 0 < p) :
    (∏ j, Z j ^ e j) * q^u = ((c / p^u:ℚ):ℂ) * x^J := by
  classical
  have h₁ := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl
    (fun j hj => h j (Finset.mem_erase.mp hj).1)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),h₁,hi,one_zpow,mul_one]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hu,zpow_mul,zpow_natCast,hq,mul_zpow] at hc
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [Rat.cast_div,Rat.cast_zpow,Rat.cast_natCast,div_mul_eq_mul_div]
  apply (eq_div_iff (zpow_ne_zero _ hn)).mpr
  rw [mul_assoc,mul_comm (q^u),hc]

private theorem eval_residue (j : Order x →+* ZMod p) (b : ℤ) (hj : j (point x) = b)
    (P : ℤ[X]) : j (aeval (point x) P) = 0 ↔ (p:ℤ) ∣ P.eval b := by
  have h : aeval (b:ZMod p) P = ((P.eval b:ℤ):ZMod p) := by
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [_root_.map_add,hA,hB,eval_add,Int.cast_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [map_eval,hj,h,ZMod.intCast_zmod_eq_zero_iff_dvd]

omit [Fact p.Prime] in
private def clean (p : ℕ) (b : ℤ) (P : ℤ[X]) : ℤ[X] :=
  if (p:ℤ) ∣ P.eval b then 1 else P

private theorem normalize_product (h3 : 3 ≤ p) (g : (ZMod p)[X] →+* S)
    (f : Order x →+* S) (j : Order x →+* ZMod p)
    (hf : f (point x) = g X) (hj : f (point x)^p = (g.comp C) (j (point x)))
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹)
    (b : ℤ) (hb : Valid p b) (L : ℤ[X]) (hjb : j (point x) = b)
    (hL : C (p:ℤ) * L = (X - C b)^p - X^p + C b)
    (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (P : ι → ℤ[X]) (N s : ι → ℤ)
    (hn : ∀ i, (∏ k, σ k (aeval x (P i))) = (N i:ℂ) * (2:ℂ)^(s i))
    (e : ι → ℤ) (J : ℤ) (c : ℚ) (hc : (∏ i, aeval x (P i) ^ e i) = c * x^J)
    (hex : ∀ i, e i ≠ 0 → (p:ℤ) ∣ N i → ¬ (p:ℤ)^2 ∣ N i)
    (hdiv : ∀ i, (p:ℤ) ∣ N i → (p:ℤ) ∣ e i)
    (huniq : ∀ i k, e i ≠ 0 → e k ≠ 0 → (p:ℤ) ∣ N i → (p:ℤ) ∣ N k → i = k) :
    ∃ (q : Order x) (d : ZMod p) (u : ℤ) (c' : ℚ),
      (q:ℂ) ≠ 0 ∧ d ≠ 0 ∧
      (∏ i, aeval x (clean p b (P i)) ^ e i) * (q:ℂ)^u = c' * x^J ∧
      IsUnit (g (if u = 0 then 1 else L.map (Int.castRingHom (ZMod p)))) ∧
      f q = g (C d) * g (if u = 0 then 1 else L.map (Int.castRingHom (ZMod p))) := by
  classical
  have hd (i) (hi : (p:ℤ) ∣ (P i).eval b) : (p:ℤ) ∣ N i := by
    by_contra h
    have hn' : (∏ k, σ k ((aeval (point x) (P i) : Order x):ℂ)) = (N i:ℂ) * (2:ℂ)^(s i) := by
      have hv : ((aeval (point x) (P i) : Order x):ℂ) = aeval x (P i) :=
        map_eval (Order x).val.toRingHom (point x) (P i)
      rw [hv,hn]
    exact norm_residue h3 j hx σ _ _ _ h hn' ((eval_residue j b hjb _).mpr hi)
  have same (i) (h : e i ≠ 0 → ¬ (p:ℤ) ∣ (P i).eval b) :
      aeval x (clean p b (P i)) ^ e i = aeval x (P i) ^ e i := by
    by_cases he : e i = 0
    · simp [he]
    · simp [clean,h he]
  by_cases ha : ∃ i, e i ≠ 0 ∧ (p:ℤ) ∣ (P i).eval b
  · obtain ⟨i,he,hi⟩ := ha
    obtain ⟨q,d,hq,hq0,hd0,hu,hq'⟩ := normalized_unit h3 g f j hf hj hx b hb L hL σ
      (P i) _ _ (hn i) (hd i hi) (hex i he (hd i hi)) hi
    obtain ⟨u,hui⟩ := hdiv i (hd i hi)
    have hu0 : u ≠ 0 := by intro hh; rw [hh,mul_zero] at hui;exact he hui
    refine ⟨q,d,u,c/p^u,hq0,hd0,?_,by simpa [hu0] using hu,by simpa [hu0] using hq'⟩
    apply replace_one (fun i => aeval x (P i)) _ e i (by simp [clean,hi]) _ _ _ hq hui J c hc hp.out.pos
    intro k hk
    exact same k fun hke hk' => hk (huniq k i hke he (hd k hk') (hd i hi))
  · refine ⟨1,1,0,c,by simp,one_ne_zero,?_,by simp,by simp⟩
    rw [zpow_zero,mul_one,← hc]
    exact Finset.prod_congr rfl fun i _ => same i fun he hi => ha ⟨i,he,hi⟩

theorem local_relation (h3 : 3 ≤ p)
    (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hr : conj x = x)
    (b : ℤ) (hb : Valid p b) (L : ℤ[X])
    (hL : C (p:ℤ) * L = (X - C b)^p - X^p + C b)
    (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (P : ι → ℤ[X]) (N s : ι → ℤ)
    (hn : ∀ i, (∏ k, σ k (aeval x (P i))) = (N i:ℂ) * (2:ℂ)^(s i))
    (hy : ∀ i, aeval x (P i) ≠ 0)
    (e : ι → ℤ) (J : ℤ) (c : ℚ) (hc : (∏ i, aeval x (P i) ^ e i) = c * x^J)
    (hex : ∀ i, e i ≠ 0 → (p:ℤ) ∣ N i → ¬ (p:ℤ)^2 ∣ N i)
    (hdiv : ∀ i, (p:ℤ) ∣ N i → (p:ℤ) ∣ e i)
    (huniq : ∀ i k, e i ≠ 0 → e k ≠ 0 → (p:ℤ) ∣ N i → (p:ℤ) ∣ N k → i = k) :
    ∃ (R : ι → (ZMod p)[X]) (u : ℤ) (c₀ : ZMod p),
      (∀ i, ¬ (p:ℤ) ∣ N i → R i = (P i).map (Int.castRingHom (ZMod p))) ∧
      unitRelation (AdjoinRoot.mk ((X - C (b : ZMod p)) ^ p))
        (tailFactors R (L.map (Int.castRingHom (ZMod p))) u) (tailPowers e (-J) u) c₀ := by
  classical
  let W := (X - C (b : ZMod p)) ^ p
  let S := AdjoinRoot W
  let g : (ZMod p)[X] →+* S := AdjoinRoot.mk W
  let G : ZMod p →+* S := g.comp C
  let : Nontrivial S := by
    refine ⟨⟨g 1,0,?_⟩⟩
    intro h
    obtain ⟨V,hV⟩ := (show g 1 = 0 ↔ W ∣ 1 from AdjoinRoot.mk_eq_zero).mp h
    have hh := congrArg (Polynomial.eval (b:ZMod p)) hV
    simp [W,zero_pow hp.out.ne_zero] at hh
  let : CharP S p := by
    constructor
    intro n
    rw [← _root_.map_natCast G,map_eq_zero_iff _ G.injective]
    exact CharP.cast_eq_zero_iff (ZMod p) p n
  obtain ⟨f,j,hf,hjb,hj⟩ := maps g ho hz hx hr b hb
    ((show g W = 0 ↔ W ∣ W from AdjoinRoot.mk_eq_zero).mpr (dvd_refl W))
  obtain ⟨q,d,u,c',hq0,hd,he,hu,hq⟩ := normalize_product h3 g f j hf hj hx b hb L hjb hL
    σ P N s hn e J c hc hex hdiv huniq
  let T := fun i => clean p b (P i)
  let R := fun i => (T i).map (Int.castRingHom (ZMod p))
  let Z := fun i => aeval (point x) (T i)
  let B : ι ⊕ Bool → Order x := Sum.elim Z (fun k => if k then q else point x)
  let D : ι ⊕ Bool → ZMod p := Sum.elim (fun _ => 1) (fun k => if k then d else 1)
  let A := tailFactors R (L.map (Int.castRingHom (ZMod p))) u
  let E := tailPowers e (-J) u
  let v := (Order x).val.toRingHom
  have vx : v (point x) = x := rfl
  have vz (i) : v (Z i) = aeval x (T i) := map_eval v (point x) (T i)
  have x0 : x ≠ 0 := by
    intro h
    have h' : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0 := by positivity
    exact h' (hx.symm.trans (by rw [h,zero_pow hp.out.ne_zero]))
  have bn (i) : v (B i) ≠ 0 := by
    rcases i with i|(_|_)
    · change v (Z i) ≠ 0
      rw [vz]
      unfold T clean
      split
      · simp
      · exact hy i
    · exact x0
    · exact hq0
  have dn (i) : D i ≠ 0 := by
    rcases i with i|(_|_)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact hd
  have au (i) : IsUnit (g (A i)) := by
    rcases i with i|(_|_)
    · change IsUnit (g (R i))
      rw [show g (R i) = f (Z i) from (eval_reduce g f hf (T i)).symm]
      apply unit_of_residue f j G hj
      unfold Z T clean
      split
      · simp
      · exact mt (eval_residue j b hjb _).mp (by assumption)
    · change IsUnit (g X)
      rw [← hf]
      apply unit_of_residue f j G hj
      intro hx0
      have hx' : (2:Order x)^((p+1)/2) * point x ^ p = 1 := by
        apply (show Function.Injective v from fun _ _ h => Subtype.ext h)
        rw [_root_.map_mul,_root_.map_pow,map_ofNat,_root_.map_pow,vx,hx,
          _root_.map_one,mul_inv_cancel₀ (by positivity)]
      have hh := congrArg j hx'
      rw [_root_.map_mul,_root_.map_pow,_root_.map_pow,hx0,zero_pow hp.out.ne_zero,
        mul_zero,_root_.map_one] at hh
      exact zero_ne_one hh
    · exact hu
  have val (i) : f (B i) = g (C (D i)) * g (A i) := by
    rcases i with i|(_|_)
    · change f (Z i) = g (C 1) * g (R i)
      rw [_root_.map_one,_root_.map_one,one_mul]
      exact eval_reduce g f hf _
    · change f (point x) = g (C 1) * g X
      rw [_root_.map_one,_root_.map_one,one_mul,hf]
    · exact hq
  have prod : (∏ i, v (B i)^E i) = c' := by
    rw [Fintype.prod_sum_type,Fintype.prod_bool]
    change (∏ i, v (Z i)^e i) * (v q ^ u * (v (point x)) ^ (-J)) = _
    simp only [vz,vx]
    rw [← mul_assoc,show (∏ i, aeval x (T i)^e i) * v q ^ u = c' * x^J from he,
      mul_assoc,zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ x0),mul_one]
  obtain ⟨c₀,hc₀⟩ := reduce_scalar_product v (fun _ _ h => Subtype.ext h) f g B E A D
    bn au dn val c' prod
  refine ⟨R,u,c₀,?_,hc₀⟩
  intro i hi
  have hn' : (∏ k, σ k ((aeval (point x) (P i) : Order x):ℂ)) = (N i:ℂ) * (2:ℂ)^(s i) := by
    have hv : ((aeval (point x) (P i) : Order x):ℂ) = aeval x (P i) := map_eval v (point x) _
    rw [hv,hn]
  have h : ¬ (p:ℤ) ∣ (P i).eval b :=
    mt (eval_residue j b hjb _).mpr (norm_residue h3 j hx σ _ _ _ hi hn')
  simp [R,T,clean,h]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.local_relation
end

-- ConstructSlices.lean
/-! Partitioning the original logarithms by a reduced orbit and a vertex.
The products use the original arguments, without changing logarithm branches. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial BBP.Coordinates
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {p a N k : ℕ} {b z ζ y v x R : ℂ} {A : ℕ → ℚ}

structure OrbitList (p N : ℕ) (b : ℂ) (k : ℕ) where
  β : Fin k → ℂ
  mem : ∀ i, ReducedPhase p N b (β i)
  sep : ∀ i j, (∃ σ : AutC, σ (β i) = β j) → i = j
  cover : ∀ y, ReducedPhase p N b y → ∃ i : Fin k, ∃ σ : AutC, σ (β i) = y
  G : ∀ i, OrbitFactor (β i)
  P : Fin k → ℚ[X]
  poly : ∀ i, ∀ u : ℂ, u ≠ 0 → aeval u (P i) = ∏ y ∈ (G i).points, (1-y*u)

theorem orbit_list (p : ℕ) (hb : b^2 = 2) (hN : 0 < N) (hz : IsPrimitiveRoot z N) :
    ∃ k : ℕ, Nonempty (OrbitList p N b k) := by
  obtain ⟨k,β,hm,hs,hc⟩ := phase_representatives p b hN hz
  let G i := Classical.choice (OrbitFactor.exists_of_algebraic ((hm i).alg hb))
  choose P hP using fun i => reciprocal_orbit ((hm i).alg hb) (G i)
  exact ⟨k,⟨⟨β,hm,hs,hc,G,P,hP⟩⟩⟩

variable (L : OrbitList p N b k)

def OrbitList.slice (z ζ : ℂ) (i : Fin k) (j : Fin p) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun l => b*z^l.val / ζ^j.val ∈ (L.G i).points)

theorem OrbitList.slice_mem (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (i : Fin k) (j : Fin p) (l : Fin N) :
    l ∈ L.slice z ζ i j ↔ ∃ σ : AutC, b*z^l.val = ζ^j.val * σ (L.β i) := by
  classical
  rw [slice,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    (L.G i).mem_points ((L.mem i).alg hb)]
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ,by rw [h,mul_div_cancel₀ _ (pow_ne_zero _ (hζ.ne_zero hp.ne_zero))]⟩
  · rintro ⟨σ,h⟩
    exact ⟨σ,by rw [h,mul_div_cancel_left₀ _ (pow_ne_zero _ (hζ.ne_zero hp.ne_zero))]⟩

theorem OrbitList.disjoint_slices (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hev : Even N) {i i' : Fin k} {j j' : Fin p} {l : Fin N}
    (h : l ∈ L.slice z ζ i j) (h' : l ∈ L.slice z ζ i' j') : i = i' ∧ j = j' := by
  obtain ⟨σ,he⟩ := (L.slice_mem hp hζ hb _ _ _).mp h
  obtain ⟨τ,hf⟩ := (L.slice_mem hp hζ hb _ _ _).mp h'
  obtain ⟨hj,hi⟩ := reduced_unique hp hζ hb ((L.mem i).mapped ho hev hb σ)
    ((L.mem i').mapped ho hev hb τ) (he.symm.trans hf)
  refine ⟨L.sep _ _ ⟨σ.trans τ.symm,?_⟩,hj⟩
  change τ.symm (σ (L.β i)) = _
  rw [hi,τ.symm_apply_apply]

theorem OrbitList.vertex_product (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p)
    (hb : b^2 = 2) (hN : 0 < N) (hev : Even N) (hd : p ∣ N) (hz : IsPrimitiveRoot z N)
    (hx : x ≠ 0) (i : Fin k) (j : Fin p) :
    ∏ l ∈ L.slice z ζ i j, (1 - b*x*z^l.val) = aeval (ζ^j.val*x) (L.P i) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hz0 := pow_ne_zero j.val (hζ.ne_zero hp.ne_zero)
  have b0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  rw [L.poly _ _ (mul_ne_zero hz0 hx)]
  refine Finset.prod_bij (fun l _ => b*z^l.val / ζ^j.val) ?_ ?_ ?_ ?_
  · intro l hl
    exact (Finset.mem_filter.mp hl).2
  · intro l _ m _ h
    have he : b*z^l.val = b*z^m.val := by
      rw [← div_mul_cancel₀ (b*z^l.val) hz0,h,div_mul_cancel₀ _ hz0]
    exact Fin.ext (hz.pow_inj l.isLt m.isLt (mul_left_cancel₀ b0 he))
  · intro y hy
    obtain ⟨σ,rfl⟩ := ((L.G i).mem_points ((L.mem i).alg hb) _).mp hy
    obtain ⟨u,hu,he,_⟩ := (L.mem i).mapped ho hev hb σ
    have ha : (ζ^j.val*u)^N = 1 := by
      rw [mul_pow,hu,mul_one,← pow_mul,Nat.mul_comm,pow_mul,
        (hζ.pow_eq_one_iff_dvd _).mpr hd,one_pow]
    obtain ⟨l,hl,hl'⟩ := hz.eq_pow_of_pow_eq_one ha
    have h : b*z^l = ζ^j.val * σ (L.β i) := by rw [hl',he]; ring
    refine ⟨⟨l,hl⟩,(L.slice_mem hp hζ hb _ _ _).mpr ⟨σ,h⟩,?_⟩
    change b*z^l / ζ^j.val = _
    rw [h,mul_div_cancel_left₀ _ hz0]
  · intro l _
    field_simp

theorem OrbitList.trace_sum (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p)
    (ha : 0 < a) (ha' : a < p) (hb : b^2 = 2) (hN : 0 < N) (hev : Even N)
    (hd : p ∣ N) (hz : IsPrimitiveRoot z N) (H : OrbitAverage N b ζ)
    (hA : OnResidue p N (2*a) A) (d : ℕ) (e : Fin k → ℤ)
    (he : ∀ i, (e i : ℂ) = d * tracedWeight H p A (L.β i)) (l : Fin N) :
    (d:ℂ) * tracedWeight H p A (b*z^l.val) =
      ∑ j : Fin p, ∑ i : Fin k,
        if l ∈ L.slice z ζ i j then ((ζ^(2*a))⁻¹)^j.val * (e i:ℂ) else 0 := by
  classical
  by_cases h : ∃ (i : Fin k) (j : Fin p), l ∈ L.slice z ζ i j
  · obtain ⟨i,j,hl⟩ := h
    obtain ⟨σ,hs⟩ := (L.slice_mem hp hζ hb _ _ _).mp hl
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [ite_eq_left hl,hs,weight_translate hp ho hζ hb (L.mem i) H hA,he,mul_left_comm]
      · intro i' _ hi'
        exact ite_eq_right (fun h' => hi' (L.disjoint_slices hp ho hζ hb hev h' hl).1)
    · intro j' _ hj'
      refine Finset.sum_eq_zero ?_
      intro i' _
      exact ite_eq_right (fun h' => hj' (L.disjoint_slices hp ho hζ hb hev h' hl).2)
  · have hu : (z^l.val)^N = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have h0 : tracedWeight H p A (b*z^l.val) = 0 := by
      rcases weight_dichotomy hp ho hζ ha ha' hb hN hd ⟨_,hu,rfl⟩ H hA with
        ⟨j,y,hy,he'⟩ | h0
      · obtain ⟨i,σ,hσ⟩ := L.cover y hy
        exact (h ⟨i,j,(L.slice_mem hp hζ hb _ _ _).mpr ⟨σ,by rw [hσ,he']⟩⟩).elim
      · exact h0
    rw [h0,mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    exact ite_eq_right (fun h' => h ⟨i,j,h'⟩)

#print axioms orbit_list
#print axioms OrbitList.disjoint_slices
#print axioms OrbitList.vertex_product
#print axioms OrbitList.trace_sum
end BBP.Prime13
end

-- ConstructTrace.lean
/-! The orbit trace for the original supported dyadic series. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial BBP.Coordinates BBP.Transform
open scoped ComplexConjugate
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {p a N k : ℕ} {b z ζ x R : ℂ} {A : ℕ → ℚ} {W : ℝ}

def GoodOrbit (d : Traced p a W) : Prop :=
  ∃ β : Fin d.k → ℂ,
    (∀ i, ∃ n : ℕ, 0 < n ∧ p.Coprime n ∧ IsPrimitiveRoot ((β i)^2/2) n) ∧
    (∀ i j, (∃ σ : AutC, σ (β i) = β j) → i = j) ∧
    (∀ i, ∃ G : OrbitFactor (β i), ∀ u : ℂ, u ≠ 0 →
      aeval u (d.P i) = ∏ y ∈ G.points, (1-y*u)) ∧
    ∀ y : ℂ, (y^2/2)^60 = 1 → ∃ i, ∃ σ : AutC, σ (β i) = y

theorem grid_multiple (hp : p.Prime) (hg : Grid p a W) :
    ∃ (m : ℕ) (A : ℕ → ℚ), 0 < m ∧ 120 ∣ 2*m*p ∧ OnResidue p (2*m*p) (2*a) A ∧
      HasSum (term 1 (2^m) (2*m*p) A) (target p a W) := by
  obtain ⟨m,A,hm,hA,hs⟩ := hg
  have hm' : 0 < 2*m := by omega
  refine ⟨m*120,pack (2^m) (2*m*p) A,by positivity,?_⟩
  rw [show 2*(m*120)*p = 120*(2*m*p) by ring,pow_mul]
  refine ⟨dvd_mul_right _ _,pack_residue hp.pos hm' hA _ _,?_⟩
  rw [funext (pack_term 1 _ (Nat.mul_pos hm' hp.pos) A 120)]
  exact group_hasSum (by decide : 0 < 120) hs

theorem small_phase (hp : p.Prime) (h17 : 17 ≤ p) (hb : b^2 = 2) (hd : 120 ∣ N)
    {y : ℂ} (h : (y^2/2)^60 = 1) : ReducedPhase p N b y := by
  have h2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  have h3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
  have h5 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p))
  have ht : (y/b)^120 = 1 := by
    rw [show 120 = 2*60 by decide,pow_mul,div_pow,hb,h]
  have b0 : b ≠ 0 := by intro h'; rw [h'] at hb; norm_num at hb
  refine ⟨y/b,?_,(mul_div_cancel₀ _ b0).symm,120,by decide,?_,ht⟩
  · obtain ⟨j,hj⟩ := hd
    rw [hj,pow_mul,ht,one_pow]
  · exact ((h2.pow_right 3).mul_right h3).mul_right h5

theorem construct_presentation (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (ha' : a < p)
    (hw : W ∈ sineSpace p) (hζ : IsPrimitiveRoot ζ p) (hb : b^2 = 2)
    (hN : 0 < N) (hev : Even N) (hd : p ∣ N) (hz : IsPrimitiveRoot z N)
    (hA : OnResidue p N (2*a) A) (hr : R^(2*p) = 2) (h0 : R ≠ 0) (hx : x⁻¹ = R^(p+1))
    (L : OrbitList p N b k) :
    Nonempty (TracePresentation p N A (R^(2*a)*((W:ℂ)/Complex.I)) W (b*x) z x ζ
      ((ζ^(2*a))⁻¹) L.P) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,inv_zero] at hx
    exact pow_ne_zero _ h0 hx.symm
  obtain ⟨H⟩ := orbit_average_exists hN hz hb ζ
  choose c hc using fun i => weight_rational hp ho hζ hb (L.mem i) H A
  obtain ⟨d,hD,e,he⟩ := clearIntegers c
  have he' (i : Fin k) : (e i : ℂ) = d * tracedWeight H p A (L.β i) := by
    rw [hc]
    exact_mod_cast he i
  let F : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun y => (d:ℂ)*H.F (y/R^(2*a))
      map_add' := by intros; rw [add_div,map_add,mul_add]
      map_smul' := by
        intro q y
        simp only [RingHom.id_apply,Rat.smul_def,mul_div_assoc]
        rw [H.mul _ (fun τ _ => map_ratCast τ _),mul_left_comm] }
  have hf (τ : AutC) (hτ : τ ζ = ζ) : τ ((W:ℂ)/Complex.I) = (W:ℂ)/Complex.I := by
    obtain ⟨v,hv⟩ := sine_expansion hp.pos hζ hw
    rw [hv]
    simp only [map_sum,map_mul,map_pow,map_ratCast,hτ]
  have hpos := H.pos
  refine ⟨⟨F, (d:ℚ)*H.D,e,L.slice z ζ,by positivity,?_,?_,
    L.vertex_product hp ho hζ hb hN hev hd hz hx0⟩⟩
  · change (d:ℂ)*H.F (R^(2*a)*((W:ℂ)/Complex.I)/R^(2*a)) = _
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ h0),H.fixed _ hf]
    push_cast
    ring
  · intro l
    change (d:ℂ)*H.F (rawWeight N A (b*x*z^l.val)/R^(2*a)) = _
    rw [show b*x*z^l.val = b*z^l.val*x by ring,normalize_weight hp ho ha' hA H hr h0 hx]
    exact L.trace_sum hp ho hζ ha ha' hb hN hev hd hz H hA d e he' l

/-- Every supported series has the required rational trace. The orbit
polynomials are pairwise separated and have orders coprime to p. -/
theorem trace_step (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hap : a < p)
    (hw : W ∈ sineSpace p) (h17 : 17 ≤ p) : TraceStep p a W GoodOrbit := by
  intro hg
  obtain ⟨m,A,hm,h120,hA,hs⟩ := grid_multiple hp hg
  let N := 2*m*p
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos (by decide) hm) hp.pos
  have hev : Even N := ⟨m*p,by unfold N; ring⟩
  have hd : p ∣ N := dvd_mul_left _ _
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  let ζ := Complex.exp (2*Real.pi*Complex.I/p)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have h2 : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ho; omega)
  have hcp : a.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)).symm
  have hq : IsPrimitiveRoot ((ζ^(2*a))⁻¹) p :=
    (hζ.pow_of_coprime _ (h2.mul_left hcp)).inv
  let r := (2:ℝ) ^ (((2*p:ℕ):ℝ)⁻¹)
  have hp0 := hp.pos
  have hr : r^(2*p) = 2 := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  have ha' : r^(2*a) = (2:ℝ)^((a:ℝ)/p) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    field_simp
  let R := (r:ℂ)
  let b := R^p
  let x := (R^(p+1))⁻¹
  have hR : R^(2*p) = 2 := by unfold R; rw [← Complex.ofReal_pow,hr]; norm_num
  have h0 : R ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hR
    norm_num at hR
  have hb : b^2 = 2 := by unfold b; rw [← pow_mul,Nat.mul_comm,hR]
  have hx : x⁻¹ = R^(p+1) := inv_inv _
  have htx : b*x = R⁻¹ := by
    unfold b x
    rw [pow_succ,mul_inv]
    field_simp
  have ht : (b*x)^N = (((2:ℚ)^m:ℚ):ℂ)⁻¹ := by
    rw [htx,inv_pow,show N = (2*p)*m by unfold N; ring,pow_mul,hR]
    norm_num
  have hx' : x^p = ((2:ℂ)^((p+1)/2))⁻¹ := by
    have hit : (p+1)*p = 2*p*((p+1)/2) := by
      rw [mul_right_comm 2 p,show 2*((p+1)/2) = p+1 by have := Nat.odd_iff.mp ho; omega]
    unfold x
    rw [inv_pow,← pow_mul,hit,pow_mul,hR]
  have hconj : conj x = x := by
    unfold x R
    rw [map_inv₀,map_pow,Complex.conj_ofReal]
  have htgt : (target p a W:ℂ) = R^(2*a)*((W:ℂ)/Complex.I) * (Real.pi*Complex.I) := by
    unfold target R
    rw [← Complex.ofReal_pow,ha',Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [Complex.I_ne_zero]
  have hralg : IsAlgebraic ℚ R := by
    apply IsAlgebraic.of_pow (by positivity : 0 < 2*p)
    rw [hR]
    exact ⟨X-C 2,(monic_X_sub_C (2:ℚ)).ne_zero,by simp⟩
  have hw' := (hralg.pow (2*a)).mul (sineSpace_cyclotomic hp.pos hw).1
  obtain ⟨k,⟨L⟩⟩ := orbit_list p hb hN hz
  obtain ⟨t⟩ := construct_presentation hp ho ha hap hw hζ hb hN hev hd hz hA hR h0 hx L
  refine ⟨⟨m,k,A,_,_,_,_,_,_,L.P,hm,hz,ht,hx',hconj,hζ,hq,hw',htgt,hs,t⟩,?_⟩
  exact ⟨L.β,fun i => (L.mem i).order hb,L.sep,(fun i => ⟨L.G i,L.poly i⟩),
    fun y hy => L.cover y (small_phase hp h17 hb h120 hy)⟩

#print axioms construct_presentation
#print axioms trace_step
end BBP.Prime13
end

-- PadicOrbit.lean
/-! An active exceptional factor is unique and has exponent divisible by p. -/
noncomputable section
namespace BBP.Prime13.Padic
open Polynomial BBP.Plane
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {p : ℕ} [hp : Fact p.Prime] {x ζ : ℂ} {ι : Type} [Fintype ι]

theorem at_prime (h17 : 17 ≤ p) (d : OrbitData p ι)
    (i : ι) (h : p ∣ d.T i) : PrimAt (d.n i) (d.T i) p := by
  have hpos := d.pos i
  have h0 := h.trans (d.toNormData.divides i)
  change p ∣ 2 ^ d.n i - 1 at h0
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h0
  rw [Nat.cast_sub (by have := one_lt_pow₀ (by decide : (1:ℕ) < 2) hpos.ne'; omega),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at he
  refine ⟨hp.out,by omega,h,?_⟩
  let m := orderOf (2:ZMod p)
  obtain ⟨r,hr⟩ := orderOf_dvd_of_pow_eq_one he
  change d.n i = m*r at hr
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro hz;rw [hz,zero_mul] at hr;omega)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hr;omega)
  by_cases h1 : r = 1
  · rw [hr,h1,mul_one]
  have hq : OrderQuotients 2 1 (d.n i) (d.T i) := by
    rw [d.norm]
    apply (d.F i).orderQuotients (by decide) _ (d.prim i)
    push_cast
    ring
  have ht := (show (p:ℤ) ∣ (d.T i:ℤ) by exact_mod_cast h).trans
    (hq m r hm (by omega) hr)
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ht
  have hm1 : (2:ZMod p)^m = 1 := pow_orderOf_eq_one _
  have hz : (r:ZMod p) = 0 := by simpa [hm1] using hu
  have hrp := Nat.le_of_dvd hr0 ((ZMod.natCast_eq_zero_iff r p).mp hz)
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    rw [show m = 1 by omega,pow_one] at hm1
    exact one_ne_zero (by linear_combination hm1 : (1:ZMod p) = 0)
  have hl := d.toNormData.order_bound i
  change d.n i ≤ max 20 (p - 1) at hl
  have hv := Nat.mul_le_mul hm2 hrp
  omega

theorem one_exception (h17 : 17 ≤ p) (d : OrbitData p ι)
    (i k : ι) (hi : p ∣ d.T i) (hk : p ∣ d.T k) : i = k := by
  have h := at_prime h17 d i hi
  exact d.unique i k p h hk (h.2.2.2.trans (at_prime h17 d k hk).2.2.2.symm)

theorem exponent_dvd (h17 : 17 ≤ p) (d : OrbitData p ι)
    (e : ι → ℤ) (he : ∀ i, (e i:ZMod p) = d.e i)
    (i : ι) (hi : p ∣ d.T i) : (p:ℤ) ∣ e i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he]
  by_contra hn
  have hv := d.toNormData.listed_norm i (d.toNormData.survivors h17 i hn)
  change d.T i = 1 ∨ d.T i = 3 ∨ d.T i = 5 at hv
  have h := Nat.le_of_dvd (by omega : 0 < d.T i) hi
  omega

theorem from_orbit (h17 : 17 ≤ p)
    (ho : Odd p) (hz : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hr : conj x = x)
    (d : OrbitData p ι) (σ : Fin p → (ℂ ≃ₐ[ℚ] ℂ)) (P : ι → ℤ[X]) (N s : ι → ℤ)
    (hN : ∀ i, (N i).natAbs = d.T i)
    (hn : ∀ i, (∏ k, σ k (aeval x (P i))) = (N i:ℂ) * (2:ℂ)^(s i))
    (hy : ∀ i, aeval x (P i) ≠ 0)
    (e : ι → ℤ) (he : ∀ i, (e i:ZMod p) = d.e i)
    (J : ℤ) (c : ℚ) (hc : (∏ i, aeval x (P i) ^ e i) = c * x^J)
    (hex : ∀ i, e i ≠ 0 → p ∣ d.T i → ¬ p^2 ∣ d.T i) :
    ∃ (b : ℤ) (L : ℤ[X]) (R : ι → (ZMod p)[X]) (u : ℤ) (c₀ : ZMod p),
      Valid p b ∧ C (p:ℤ) * L = (X - C b)^p - X^p + C b ∧
      (∀ i, d.toNormData.Listed i → R i = (P i).map (Int.castRingHom (ZMod p))) ∧
      unitRelation (AdjoinRoot.mk ((X - C (b : ZMod p)) ^ p))
        (tailFactors R (L.map (Int.castRingHom (ZMod p))) u) (tailPowers e (-J) u) c₀ := by
  have h3 : 3 ≤ p := by omega
  obtain ⟨b,hb⟩ := valid_lift h3
  obtain ⟨L,hL⟩ := lift_exists (p := p) b
  have hd (i) (h : (p:ℤ) ∣ N i) : p ∣ d.T i := by
    simpa [hN] using Int.natAbs_dvd_natAbs.mpr h
  have hh (i) (h : e i ≠ 0) (hi : (p:ℤ) ∣ N i) (hk : (p:ℤ)^2 ∣ N i) : False := by
    apply hex i h (hd i hi)
    simpa [hN] using Int.natAbs_dvd_natAbs.mpr hk
  obtain ⟨R,u,c₀,hR,hu⟩ := local_relation h3 ho hz hx hr b hb L hL σ P N s hn hy e J c hc
    hh (fun i hi => exponent_dvd h17 d e he i (hd i hi))
    (fun i k _ _ hi hk => one_exception h17 d i k (hd i hi) (hd k hk))
  refine ⟨b,L,R,u,c₀,hb,hL,?_,hu⟩
  intro i hi
  have hv := d.toNormData.listed_norm i hi
  change d.T i = 1 ∨ d.T i = 3 ∨ d.T i = 5 at hv
  apply hR
  intro h
  have := Nat.le_of_dvd (by omega : 0 < d.T i) (hd i h)
  omega

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.at_prime
#print axioms BBP.Prime13.Padic.one_exception
#print axioms BBP.Prime13.Padic.exponent_dvd
#print axioms BBP.Prime13.Padic.from_orbit
end

-- ConstructTurn.lean
/-! The transformed phase and its compatibility with conjugacy. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {p n m : ℕ} {β γ : ℂ}

def turn (p : ℕ) (y : ℂ) : ℂ :=
  (y^p * ((2:ℂ)^((p+1)/2))⁻¹)⁻¹

theorem turn_map (p : ℕ) (y : ℂ) (σ : AutC) : σ (turn p y) = turn p (σ y) := by
  simp only [turn,map_inv₀,_root_.map_mul,_root_.map_pow,_root_.map_ofNat]

theorem turn_order (ho : Odd p) (hc : p.Coprime n) (hz : IsPrimitiveRoot (β^2/2) n) :
    IsPrimitiveRoot ((turn p β)^2/2) n := by
  have hh : 2*((p+1)/2) = p+1 := by have := Nat.odd_iff.mp ho; omega
  have he : (turn p β)^2/2 = ((β^2/2)^p)⁻¹ := by
    unfold turn
    rw [inv_pow,mul_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm p 2,
      Nat.mul_comm ((p+1)/2) 2,hh,pow_succ,div_pow,← pow_mul]
    simp only [mul_inv,inv_inv,div_eq_mul_inv]
    field_simp
  rw [he]
  exact (hz.pow_of_coprime p hc).inv

theorem orbit_pow_two (hz : IsPrimitiveRoot (β^2/2) n) : β^(2*n) = 2^n := by
  have e := hz.pow_eq_one
  rw [div_pow,div_eq_one_iff_eq (by positivity)] at e
  rw [pow_mul,e]

theorem orbit_ne_zero (hn : 0 < n) (hz : IsPrimitiveRoot (β^2/2) n) : β ≠ 0 := by
  intro e
  have h := orbit_pow_two hz
  rw [e,zero_pow (by positivity)] at h
  exact (by positivity : (2:ℂ)^n ≠ 0) h.symm

theorem orbit_alg (hn : 0 < n) (hz : IsPrimitiveRoot (β^2/2) n) :
    IsAlgebraic ℚ β := by
  apply IsAlgebraic.of_pow (by positivity : 0 < 2*n)
  rw [orbit_pow_two hz]
  exact IsAlgebraic.pow (show IsAlgebraic ℚ (2:ℂ) from
    ⟨X-C 2,(monic_X_sub_C (2:ℚ)).ne_zero,by simp⟩) n

theorem turn_inj (ho : Odd p) (_hn : 0 < n) (hm : 0 < m) (hc : p.Coprime n)
    (hd : p.Coprime m) (hz : IsPrimitiveRoot (β^2/2) n)
    (hw : IsPrimitiveRoot (γ^2/2) m) (he : turn p β = turn p γ) : β = γ := by
  have he' : β^p = γ^p := mul_right_cancel₀
    (by positivity : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0) (inv_injective he)
  have h1 : (β/γ)^p = 1 := by rw [div_pow,he',div_self (pow_ne_zero _ (orbit_ne_zero hm hw))]
  have h2 : (β/γ)^(2*n*m) = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (orbit_ne_zero hm hw)),pow_mul β (2*n) m,
      orbit_pow_two hz,mul_right_comm 2 n m,pow_mul γ (2*m) n,orbit_pow_two hw,← pow_mul,← pow_mul,
      Nat.mul_comm n m]
  have hcp : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    have := Nat.odd_iff.mp ho
    omega)).symm
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [((hcp.mul_right hc).mul_right hd).gcd_eq_one] at h
  have hv := pow_orderOf_eq_one (β/γ)
  rw [Nat.dvd_one.mp h,pow_one,div_eq_one_iff_eq (orbit_ne_zero hm hw)] at hv
  exact hv

theorem orbit_mapped (hz : IsPrimitiveRoot (β^2/2) n) (σ : AutC) :
    IsPrimitiveRoot ((σ β)^2/2) n := by
  simpa only [_root_.map_pow,map_div₀,_root_.map_ofNat] using hz.map_of_injective σ.injective

theorem turn_sep (ho : Odd p) (hn : 0 < n) (hm : 0 < m) (hc : p.Coprime n)
    (hd : p.Coprime m) (hz : IsPrimitiveRoot (β^2/2) n)
    (hw : IsPrimitiveRoot (γ^2/2) m) (σ : AutC) (he : σ (turn p β) = turn p γ) :
    σ β = γ := by
  rw [turn_map] at he
  exact turn_inj ho hn hm hc hd (orbit_mapped hz σ) hw he

#print axioms turn_order
#print axioms turn_inj
#print axioms turn_sep
end BBP.Prime13
end

-- ConstructInteger.lean
/-! Orbit factors in integral coordinates and their constant terms. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : ℕ} {β : ℂ}

theorem dyadic_divides (hz : IsPrimitiveRoot (β^2/2) n) (F : OrbitFactor β) :
    F.poly ∣ X^(2*n) - C ((2:ℤ)^n) := by
  apply F.dvd_of_root
  rw [_root_.map_sub,_root_.map_pow,aeval_X,aeval_C,_root_.map_pow,_root_.map_ofNat,orbit_pow_two hz,sub_self]

theorem integral_reciprocal (hn : 0 < n) (hz : IsPrimitiveRoot (β^2/2) n) (F : OrbitFactor β) :
    ∃ P : ℤ[X], ∀ u : ℂ, u ≠ 0 →
      aeval u P = ∏ y ∈ F.points, (1 - y*u) := by
  classical
  have hb := orbit_alg hn hz
  let G := F.poly.map (algebraMap ℤ ℂ)
  have hsep : G.Separable := by
    have h := (minpoly.irreducible hb.isIntegral).separable.of_dvd F.minimal
    unfold G
    rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map]
    exact h.map
  have hp : F.points.val = G.roots := by
    unfold OrbitFactor.points
    rw [aroots_def,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  let d := F.points.card
  have hd : G.natDegree = d := by
    rw [(IsAlgClosed.splits G).natDegree_eq_card_roots,← hp]
    rfl
  let c := F.poly.leadingCoeff
  have hcn : (c:ℂ) ≠ 0 := by
    exact_mod_cast (leadingCoeff_ne_zero.mpr F.prim.ne_zero)
  have he (t : ℂ) : G.eval t = (c:ℂ) * ∏ y ∈ F.points, (t-y) := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots]
    unfold G
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    change _ * (G.roots.map (fun y => t-y)).prod = _ * (F.points.val.map (fun y => t-y)).prod
    rw [hp]
    simp [c]
  have hc : (c:ℂ) * c = 1 := by
    have hu : c.natAbs ∣ 1 := by
      obtain ⟨Q,hQ⟩ := dyadic_divides hz F
      have heq := congrArg Polynomial.leadingCoeff hQ
      rw [(monic_X_pow_sub_C _ (by positivity : 2*n ≠ 0)).leadingCoeff,leadingCoeff_mul] at heq
      have hh := congrArg Int.natAbs heq
      rw [Int.natAbs_mul,Int.natAbs_one] at hh
      exact ⟨_,hh⟩
    have h : c*c = 1 := by
      have ht := Nat.dvd_one.mp hu
      have e : c = 1 ∨ c = -1 := by omega
      rcases e with e | e <;> simp [e]
    exact_mod_cast h
  let P : ℤ[X] := ∑ i ∈ Finset.range (d+1), C (F.poly.coeff i * c) * X^(d-i)
  refine ⟨P,?_⟩
  intro u hu
  have h1 : aeval u P * c = G.eval u⁻¹ * u^d := by
    rw [eval_eq_sum_range' (show G.natDegree < d+1 by omega)]
    simp only [P,_root_.map_sum,_root_.map_mul,_root_.map_pow,aeval_C,aeval_X,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq : G.coeff i = (F.poly.coeff i:ℂ) := by simp [G,coeff_map]
    have hh : u^(d-i) = u^d / u^i := by
      rw [eq_div_iff (pow_ne_zero i hu),← pow_add,Nat.sub_add_cancel hi']
    rw [hq,inv_pow,hh]
    simp only [show ∀ a : ℤ, algebraMap ℤ ℂ a = (a : ℂ) from fun a => by simp,div_eq_mul_inv]
    linear_combination ((F.poly.coeff i:ℂ) * u^d * (u^i)⁻¹) * hc
  apply mul_right_cancel₀ hcn
  rw [h1,he,mul_assoc]
  have h2 : (∏ y ∈ F.points, (u⁻¹-y)) * u^d = ∏ y ∈ F.points, (1-y*u) := by
    rw [show u^d = ∏ _y ∈ F.points, u by rw [Finset.prod_const]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro y _
    rw [sub_mul,inv_mul_cancel₀ hu]
  rw [h2,mul_comm]


theorem orbit_at_int (hb : IsAlgebraic ℚ β) (F : OrbitFactor β) (k : ℤ) :
    ((F.poly.eval k:ℤ):ℂ) = (F.poly.leadingCoeff:ℂ) * ∏ y ∈ F.points, ((k:ℂ)-y) := by
  classical
  let G := F.poly.map (algebraMap ℤ ℂ)
  have hsep : G.Separable := by
    have h := (minpoly.irreducible hb.isIntegral).separable.of_dvd F.minimal
    unfold G
    rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map]
    exact h.map
  have hp : F.points.val = G.roots := by
    unfold OrbitFactor.points
    rw [aroots_def,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  let c := F.poly.leadingCoeff
  have he (t : ℂ) : G.eval t = (c:ℂ) * ∏ y ∈ F.points, (t-y) := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots]
    unfold G
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    change _ * (G.roots.map (fun y => t-y)).prod = _ * (F.points.val.map (fun y => t-y)).prod
    rw [hp]
    simp [c]
  change algebraMap ℤ ℂ (F.poly.eval k) = _
  rw [← eval_map_apply]
  exact he k

theorem orbit_at_zero (hn : 0 < n) (hz : IsPrimitiveRoot (β^2/2) n)
    (F : OrbitFactor β) : ∃ k : ℕ, F.poly.eval 0 = 2^k ∨ F.poly.eval 0 = -(2^k) := by
  have hd := _root_.map_dvd (evalRingHom (0:ℤ)) (dyadic_divides hz F)
  change F.poly.eval 0 ∣ eval 0 (X^(2*n) - C ((2:ℤ)^n)) at hd
  rw [eval_sub,eval_pow,eval_X,zero_pow (by positivity),eval_C,zero_sub,dvd_neg] at hd
  have h : (F.poly.eval 0).natAbs ∣ 2^n := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  refine ⟨k,?_⟩
  have he : |F.poly.eval 0| = (2:ℤ)^k := by
    rw [← Int.natCast_natAbs,hk,Nat.cast_pow,Nat.cast_ofNat]
  rcases le_total 0 (F.poly.eval 0) with hp|hp
  · exact Or.inl ((abs_of_nonneg hp).symm.trans he)
  · rw [abs_of_nonpos hp] at he
    exact Or.inr (by rw [← he,neg_neg])

#print axioms integral_reciprocal
#print axioms orbit_at_int
#print axioms orbit_at_zero
end BBP.Prime13
end

-- ExtractDyadic.lean
/-!
# Separation among the p conjugates of an orbit product

At a prime away from twice the phase order, only one linear factor
at each vertex can have a positive valuation. If two vertices exceed
the common fibre distance, the pth powers of the two nearby endpoints
agree. Their distance then contradicts the ultrametric inequality.
-/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

namespace DyadicPlace

theorem valuation_norm {p ℓ : ℕ} (Y : Fin p → ℂ) (N s : ℤ) (hN : N ≠ 0)
    (hprod : (∏ j, Y j) = (N:ℂ)*(2:ℂ)^s) (v : LocalValue)
    (hv : ∀ m : ℕ, m ≠ 0 → v.v m = (m.factorization ℓ : ℝ)) (h3 : 3 ≤ ℓ) :
    ∑ j, v.v (Y j) = (N.natAbs.factorization ℓ : ℝ) := by
  have h0 : (N:ℂ) ≠ 0 := by exact_mod_cast hN
  have h2 : ¬ ℓ ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hv2 : v.v 2 = 0 := by
    simpa [Nat.factorization_eq_zero_of_not_dvd h2] using hv 2 (by decide)
  have hY : ∀ j ∈ Finset.univ, Y j ≠ 0 := Finset.prod_ne_zero_iff.mp
    (by rw [hprod]; exact mul_ne_zero h0 (by positivity))
  have hn : v.v (N.natAbs:ℂ) = v.v N := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_eq_max_neg]
    rcases le_total (-N) N with hh|hh
    · rw [max_eq_left hh]
    · rw [max_eq_right hh,Int.cast_neg,v.neg]
  rw [← v.prod _ _ hY,hprod,v.mul _ _ h0 (by positivity),v.ipow (by norm_num : (2:ℂ) ≠ 0),
    hv2,mul_zero,add_zero,← hn,hv N.natAbs (Int.natAbs_pos.mpr hN).ne']

theorem two_vertices {p n ℓ : ℕ} (hp : p.Prime) (hn : 0 < n)
    (v : LocalValue) (hv : ∀ m : ℕ, m ≠ 0 → v.v m = (m.factorization ℓ : ℝ))
    (h2 : ¬ ℓ ∣ 2*n) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : 1 ≠ a) (hb1 : 1 ≠ b)
    (hua : v.v a = 0) (hub : v.v b = 0) (he : (a^p)^(2*n) = (b^p)^(2*n))
    (hne : a ≠ b) (hva : fibreDistance p ℓ < v.v (1-a))
    (hvb : fibreDistance p ℓ < v.v (1-b)) : False := by
  have hpos : 0 ≤ fibreDistance p ℓ := by
    unfold fibreDistance
    split
    · exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    · exact le_rfl
  have hv2 : v.v ((2*n:ℕ):ℂ) = 0 := by
    rw [hv _ (by positivity),Nat.factorization_eq_zero_of_not_dvd h2,Nat.cast_zero]
  have hab : a^p = b^p := v.same_power (by positivity) hv2
    (pow_ne_zero _ ha) (pow_ne_zero _ hb) (by rw [v.power ha,hua,mul_zero])
    (by rw [v.power hb,hub,mul_zero])
    (v.small_pow hua ha (Or.inr (hpos.trans_lt hva)) p)
    (v.small_pow hub hb (Or.inr (hpos.trans_lt hvb)) p) he
  have hvl : v.v p = if ℓ = p then 1 else 0 := by
    rw [hv p hp.ne_zero,hp.factorization]
    by_cases hq : ℓ = p
    · subst ℓ
      simp
    · simp [hq]
  have ht := v.ultra a 1 b ha1.symm hb1 hne
  rw [v.symm a 1, v.endpoint_distance hp hvl ha hne hab hua] at ht
  exact (lt_min hva hvb).not_ge ht

end DyadicPlace

theorem dyadic_valuation {p n ℓ : ℕ} {x ζ β : ℂ} (hp : p.Prime) (ho : Odd p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹) (hz : IsPrimitiveRoot ζ p)
    (hn : 0 < n) (hb : IsPrimitiveRoot (β^2/2) n) (hc : p.Coprime n)
    (G : OrbitFactor β) (P : ℤ[X])
    (hP : ∀ u : ℂ, u ≠ 0 → aeval u P = ∏ y ∈ G.points, (1-y*u))
    (σ : Fin p → AutC) (hσ : ∀ j, σ j x = ζ^j.val*x)
    (N s : ℤ) (hN : N ≠ 0) (hprod : (∏ j, σ j (aeval x P)) = (N:ℂ)*(2:ℂ)^s)
    (v : LocalValue) (hv : ∀ m : ℕ, m ≠ 0 → v.v m = (m.factorization ℓ : ℝ))
    (_hl : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    (∀ j, 0 ≤ v.v (σ j (aeval x P))) ∧
    (∑ j, v.v (σ j (aeval x P))) = (N.natAbs.factorization ℓ : ℝ) ∧
    (¬ ℓ ∣ 2*n → ∃ j, v.v (σ j (aeval x P)) ≤ fibreDistance p ℓ) := by
  classical
  have hn0 := hp.pos
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at hx
    exact (by positivity : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0) hx.symm
  have ha := algebraic_endpoint (y := β) (U := 2) (V := 1) (by decide) (by decide) hn
    (by simpa using hb)
  have hb' : β^(2*n) = (2:ℂ)^n := by
    have h := hb.pow_eq_one
    rw [div_pow,div_eq_one_iff_eq (by positivity)] at h
    rw [pow_mul,h]
  have hy (y : ℂ) (h : y ∈ G.points) : y^(2*n) = (2:ℂ)^n := by
    obtain ⟨τ,rfl⟩ := (G.mem_points ha y).mp h
    rw [← map_pow,hb',map_pow,map_ofNat]
  let t (j : Fin p) := ζ^j.val*x
  let δ (j : Fin p) (y : ℂ) := y*t j
  have ht (j : Fin p) : t j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz.ne_zero hp.ne_zero)) hx0
  have hδ (j : Fin p) (y : ℂ) (h : y ∈ G.points) :
      (δ j y)^(2*n) = 2^n * (t j)^(2*n) := by
    unfold δ
    rw [mul_pow,hy y h]
  have hδ0 (j : Fin p) (y : ℂ) (h : y ∈ G.points) : δ j y ≠ 0 := by
    have ht' := ht j
    intro e
    have hh := hδ j y h
    rw [e,zero_pow (by positivity)] at hh
    exact (by positivity : (2:ℂ)^n * (t j)^(2*n) ≠ 0) hh.symm
  have hv2 : v.v 2 = 0 := by
    have h2 : ¬ ℓ ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa [Nat.factorization_eq_zero_of_not_dvd h2] using hv 2 (by decide)
  have hvx : v.v x = 0 := by
    have h := congrArg v.v hx
    rw [v.power hx0,v.inv (by positivity),v.power (by norm_num : (2:ℂ) ≠ 0),hv2,
      mul_zero,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hvz : v.v ζ = 0 := by
    have h := congrArg v.v hz.pow_eq_one
    rw [v.power (hz.ne_zero hp.ne_zero),v.one] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hvt (j : Fin p) : v.v (t j) = 0 := by
    unfold t
    rw [v.mul _ _ (pow_ne_zero _ (hz.ne_zero hp.ne_zero)) hx0,
      v.power (hz.ne_zero hp.ne_zero),hvz,hvx,mul_zero,add_zero]
  have hu (j : Fin p) (y : ℂ) (h : y ∈ G.points) : v.v (δ j y) = 0 := by
    have he := congrArg v.v (hδ j y h)
    rw [v.power (hδ0 j y h),v.mul _ _ (by positivity) (pow_ne_zero _ (ht j)),
      v.power (by norm_num : (2:ℂ) ≠ 0),v.power (ht j),hv2,hvt,mul_zero,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have H (j : Fin p) :
      σ j (aeval x P) = ∏ y ∈ G.points, (1-δ j y) := by
    have hf : aeval (σ j x) P = σ j (aeval x P) := by
      rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
        aeval_algHom_apply,← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm]
    rw [← hf,hσ]
    exact hP _ (ht j)
  have hnz : ∀ j ∈ Finset.univ, σ j (aeval x P) ≠ 0 := Finset.prod_ne_zero_iff.mp
    (by rw [hprod]; exact mul_ne_zero (by exact_mod_cast hN) (by positivity))
  have hδ1 (j : Fin p) (y : ℂ) (h : y ∈ G.points) : 1 ≠ δ j y := by
    have e := hnz j (Finset.mem_univ j)
    rw [H] at e
    exact sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp e y h)
  have hV (j : Fin p) : v.v (σ j (aeval x P)) = ∑ y ∈ G.points, v.v (1 - δ j y) := by
    rw [H,v.prod _ _ (fun y h => sub_ne_zero.mpr (hδ1 j y h))]
  have hnn (j : Fin p) (y : ℂ) (h : y ∈ G.points) : 0 ≤ v.v (1 - δ j y) :=
    v.nonneg (hδ0 j y h) (hδ1 j y h) (hu j y h)
  refine ⟨fun j => by rw [hV]; exact Finset.sum_nonneg (hnn j),
    DyadicPlace.valuation_norm _ N s hN hprod v hv h3,?_⟩
  intro h2
  have hvd : v.v ((2*n:ℕ):ℂ) = 0 := by
    rw [hv _ (by positivity),Nat.factorization_eq_zero_of_not_dvd h2,Nat.cast_zero]
  by_contra! hall
  have hh (j : Fin p) : ∃ y ∈ G.points, fibreDistance p ℓ < v.v (1 - δ j y) := by
    have h := hall j
    rw [hV] at h
    have hpos : 0 ≤ fibreDistance p ℓ := by
      unfold fibreDistance
      split
      · exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
      · exact le_rfl
    have hy : ∃ y ∈ G.points, 0 < v.v (1-δ j y) := by
      by_contra! hle
      exact (hpos.trans_lt h).not_ge (Finset.sum_nonpos hle)
    obtain ⟨y,hy,hit⟩ := hy
    refine ⟨y,hy,?_⟩
    rw [Finset.sum_eq_single_of_mem y hy] at h
    · exact h
    intro z hz hne
    apply le_antisymm _ (hnn j z hz)
    by_contra! hit'
    have hd := v.same_power (by positivity : 0 < 2*n) hvd
      (hδ0 j z hz) (hδ0 j y hy) (hu j z hz) (hu j y hy)
      (Or.inr hit') (Or.inr hit) ((hδ j z hz).trans (hδ j y hy).symm)
    exact hne (mul_right_cancel₀ (ht j) hd)
  let i : Fin p := ⟨0,hp.pos⟩
  let j : Fin p := ⟨1,hp.one_lt⟩
  obtain ⟨a,ha',hit⟩ := hh i
  obtain ⟨b,hb'',hit'⟩ := hh j
  have eq : (δ i a ^p)^(2*n) = (δ j b ^p)^(2*n) := by
    have ht0 : t i = x := by simp [t,i]
    have ht1 : t j = ζ*x := by simp [t,j]
    have hζ : (ζ^(2*n))^p = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [← pow_mul,← pow_mul,Nat.mul_comm p,pow_mul (δ i a) (2*n),pow_mul (δ j b) (2*n),
      hδ i a ha',hδ j b hb'',ht0,ht1,mul_pow ζ]
    rw [mul_pow ((2:ℂ)^n),mul_pow ((2:ℂ)^n),mul_pow (ζ^(2*n)),hζ,one_mul]
  have ne : δ i a ≠ δ j b := by
    intro h
    have htt := (hδ i a ha').symm.trans ((congrArg (fun u : ℂ => u^(2*n)) h).trans (hδ j b hb''))
    have he : x^(2*n) = ζ^(2*n) * x^(2*n) := by
      simpa [t,i,j,mul_pow] using mul_left_cancel₀
        (by positivity : (2:ℂ)^n ≠ 0) htt
    have hq := hz.pow_of_coprime (2*n)
      (((Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ho; omega :
          ¬ 2 ∣ p)).symm.mul_right hc).symm)
    exact hq.ne_one hp.one_lt (mul_right_cancel₀ (pow_ne_zero _ hx0) (he.symm.trans (one_mul _).symm))
  exact DyadicPlace.two_vertices hp hn v hv h2 (hδ0 i a ha') (hδ0 j b hb'')
    (hδ1 i a ha') (hδ1 j b hb'') (hu i a ha') (hu j b hb'') eq ne hit hit'

#print axioms dyadic_valuation
end BBP.Prime13
end

-- ConstructNorm.lean
/-! Exact conjugate norm of an integral orbit polynomial on the dyadic grid. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {p n : ℕ} {β ζ x : ℂ}

theorem all_rotations (hp : 0 < p) (hz : IsPrimitiveRoot ζ p) (w : ℂ) (hw : w ≠ 0) :
    ∏ i : Fin p, (1 - ζ^i.val*w) = 1 - w^p := by
  classical
  let f := fun i : Fin p => ζ^i.val*w
  let S := Finset.univ.image f
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hw h))
  let Q : ℂ[X] := X^p - C (w^p)
  have hm : Q.Monic := monic_X_pow_sub_C _ hp.ne'
  have sub : S.val ≤ Q.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    rw [mem_roots hm.ne_zero,IsRoot.def]
    simp only [Q,f,eval_sub,eval_pow,eval_X,eval_C,mul_pow]
    rw [← pow_mul,Nat.mul_comm i.val,pow_mul,hz.pow_eq_one,one_pow,one_mul,sub_self]
  have hs : S.card = p := by
    rw [show S = Finset.univ.image f from rfl,Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨D,hD⟩ := exists_add_of_le sub
  have hc : Q.roots.card = p := by
    rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    unfold Q
    rw [natDegree_X_pow_sub_C]
  rw [hD,Multiset.card_add] at hc
  change S.card + D.card = p at hc
  have hd := Multiset.card_eq_zero.mp (show D.card = 0 by omega)
  rw [hd,add_zero] at hD
  have he : Q.eval 1 = 1 - w^p := by simp [Q]
  rw [← he,(IsAlgClosed.splits Q).eval_eq_prod_roots,hm.leadingCoeff,one_mul,hD]
  change _ = ∏ y ∈ S, (1-y)
  rw [show S = Finset.univ.image f from rfl,Finset.prod_image hi.injOn]

theorem turn_product (ho : Odd p) (hn : 0 < n) (hc : p.Coprime n)
    (hz : IsPrimitiveRoot (β^2/2) n) (G : OrbitFactor β) (F : OrbitFactor (turn p β)) :
    (∏ y ∈ G.points, (1 - (turn p y)⁻¹)) = ∏ v ∈ F.points, (1 - v⁻¹) := by
  classical
  have hb := orbit_alg hn hz
  have ht := orbit_alg hn (turn_order ho hc hz)
  refine Finset.prod_bij (fun y _ => turn p y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨σ,rfl⟩ := (G.mem_points hb _).mp hy
    exact (F.mem_points ht _).mpr ⟨σ,turn_map p β σ⟩
  · intro y hy v hv he
    obtain ⟨σ,rfl⟩ := (G.mem_points hb _).mp hy
    obtain ⟨τ,rfl⟩ := (G.mem_points hb _).mp hv
    exact turn_inj ho hn hn hc hc (orbit_mapped hz σ) (orbit_mapped hz τ) he
  · intro v hv
    obtain ⟨σ,rfl⟩ := (F.mem_points ht _).mp hv
    exact ⟨σ β,(G.mem_points hb _).mpr ⟨σ,rfl⟩,(turn_map p β σ).symm⟩

theorem orbit_ratio (hn : 0 < n) (hz : IsPrimitiveRoot (β^2/2) n) (F : OrbitFactor β) :
    ∃ N s : ℤ, N.natAbs = F.T ∧ (∏ y ∈ F.points, (1 - y⁻¹)) = (N:ℂ)*(2:ℂ)^s := by
  classical
  have hb := orbit_alg hn hz
  have he : (∏ y ∈ F.points, (1 - y⁻¹)) * ((F.poly.eval 0:ℤ):ℂ) = ((F.poly.eval 1:ℤ):ℂ) := by
    rw [orbit_at_int hb,orbit_at_int hb,mul_left_comm,← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro y hy
    obtain ⟨σ,rfl⟩ := (F.mem_points hb _).mp hy
    have h0 := orbit_ne_zero hn (orbit_mapped hz σ)
    rw [Int.cast_zero,Int.cast_one,zero_sub,mul_neg,sub_mul,one_mul,inv_mul_cancel₀ h0]
    ring
  obtain ⟨k,hk|hk⟩ := orbit_at_zero hn hz F
  · refine ⟨F.poly.eval 1,-(k:ℤ),rfl,?_⟩
    rw [hk,Int.cast_pow,Int.cast_ofNat] at he
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,eq_div_iff (by positivity)]
    exact he
  · refine ⟨-F.poly.eval 1,-(k:ℤ),Int.natAbs_neg _,?_⟩
    rw [hk,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,mul_neg] at he
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,eq_div_iff (by positivity),Int.cast_neg,← he,neg_neg]

theorem orbit_value_norm (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p)
    (hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹)
    (hn : 0 < n) (hc : p.Coprime n) (hz : IsPrimitiveRoot (β^2/2) n)
    (G : OrbitFactor β) (F : OrbitFactor (turn p β)) :
    ∃ (P : ℤ[X]) (N s : ℤ), (∀ u : ℂ, u ≠ 0 → aeval u P = ∏ y ∈ G.points, (1-y*u)) ∧
      N.natAbs = F.T ∧ (∏ j : Fin p, aeval (ζ^j.val*x) P) = (N:ℂ)*(2:ℂ)^s := by
  classical
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at hx
    exact (by positivity : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0) hx.symm
  obtain ⟨P,hP⟩ := integral_reciprocal hn hz G
  obtain ⟨N,s,he,hs⟩ := orbit_ratio hn (turn_order ho hc hz) F
  refine ⟨P,N,s,hP,he,?_⟩
  rw [← hs,← turn_product ho hn hc hz G F]
  simp only [fun j : Fin p => hP _ (mul_ne_zero (pow_ne_zero j.val (hζ.ne_zero hp.ne_zero)) hx0)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl ?_
  intro y hy
  obtain ⟨σ,rfl⟩ := (G.mem_points (orbit_alg hn hz) _).mp hy
  have h0 := orbit_ne_zero hn (orbit_mapped hz σ)
  simp_rw [mul_left_comm (σ β) _ x]
  rw [all_rotations hp.pos hζ _ (mul_ne_zero h0 hx0),mul_pow,hx,turn,inv_inv]

#print axioms all_rotations
#print axioms turn_product
#print axioms orbit_ratio
#print axioms orbit_value_norm
end BBP.Prime13
end

-- ConstructOrbits.lean
/-! Orbit data extracted from the actual dyadic series. All auxiliary
indices with vanishing exponent and order above twenty are removed. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

structure Orbits (p : ℕ) (ι : Type) [Fintype ι] where
  x : ℂ
  ζ : ℂ
  σ : Fin p → AutC
  β : ι → ℂ
  n : ι → ℕ
  G : ∀ i, OrbitFactor (β i)
  F : ∀ i, OrbitFactor (turn p (β i))
  P : ι → ℤ[X]
  N : ι → ℤ
  s : ι → ℤ
  e : ι → ℤ
  J : ℤ
  c : ℚ
  hx : x^p = ((2:ℂ)^((p+1)/2))⁻¹
  hx0 : x ≠ 0
  hr : conj x = x
  hζ : IsPrimitiveRoot ζ p
  hσ : ∀ j, σ j x = ζ^j.val*x
  hn : ∀ i, 0 < n i
  hc : ∀ i, p.Coprime (n i)
  hz : ∀ i, IsPrimitiveRoot ((β i)^2/2) (n i)
  sep : ∀ i j, (∃ τ : AutC, τ (β i) = β j) → i=j
  cover : ∀ y : ℂ, (∃ m : ℕ, 0 < m ∧ m ≤ 20 ∧ (y^2/2)^m = 1 ∧ m ∣ 60) →
    ∃ i, ∃ τ : AutC, τ (β i) = y
  poly : ∀ i, ∀ u : ℂ, u ≠ 0 → aeval u (P i) = ∏ y ∈ (G i).points, (1-y*u)
  hN : ∀ i, N i ≠ 0
  hy : ∀ i, aeval x (P i) ≠ 0
  norm : ∀ i, (N i).natAbs = (F i).T
  prod : ∀ i, (∏ j, σ j (aeval x (P i))) = (N i:ℂ)*(2:ℂ)^(s i)
  active : ∀ i, 20 < n i → e i ≠ 0
  hne : ∃ i, ¬ (p:ℤ) ∣ e i
  rel : (∏ i, aeval x (P i) ^ e i) = c*x^J

variable {p a : ℕ} {W : ℝ}

theorem Orbits.transformed {ι : Type} [Fintype ι] (D : Orbits p ι) (ho : Odd p) (i : ι) :
    IsPrimitiveRoot ((turn p (D.β i))^2/2) (D.n i) :=
  turn_order ho (D.hc i) (D.hz i)

theorem Orbits.separate {ι : Type} [Fintype ι] (D : Orbits p ι) (ho : Odd p)
    (i j : ι) (h : ∃ τ : AutC, τ (turn p (D.β i)) = turn p (D.β j)) : i = j := by
  obtain ⟨τ,hτ⟩ := h
  exact D.sep i j ⟨τ,turn_sep ho (D.hn i) (D.hn j) (D.hc i) (D.hc j)
    (D.hz i) (D.hz j) τ hτ⟩

theorem grid_orbits [hp : Fact p.Prime] (ho : Odd p) (ha : 0 < a) (hap : a < p)
    (hw : W ∈ sineSpace p) (hw0 : W ≠ 0) (h17 : 17 ≤ p) (hg : Grid p a W) :
    ∃ k : ℕ, Nonempty (Orbits p (Fin k)) := by
  classical
  obtain ⟨d,β,horder,hsep,hpoly,hcover⟩ := trace_step hp.out ho ha hap hw h17 hg
  obtain ⟨e,c,J,hne,he⟩ := relation_of_trace ho hw hw0 d
  choose n hn hc hz using horder
  choose G hG using hpoly
  let F i := Classical.choice
    (OrbitFactor.exists_of_algebraic (orbit_alg (hn i) (turn_order ho (hc i) (hz i))))
  choose P N s hP hT hprod using fun i =>
    orbit_value_norm hp.out ho d.hζ d.hx (hn i) (hc i) (hz i) (G i) (F i)
  have hx0 : d.x ≠ 0 := by
    intro h
    have h' := d.hx
    rw [h,zero_pow hp.out.ne_zero] at h'
    exact (by positivity : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0) h'.symm
  have matchP (i) : aeval d.x (P i) = aeval d.x (d.P i) := by
    rw [hP i _ hx0,hG i _ hx0]
  have hN (i) : N i ≠ 0 := by
    have hv := orbit_divides (F i) (turn_order ho (hc i) (hz i))
    have ht := one_lt_pow₀ (by decide : (1:ℕ)<2) (hn i).ne'
    have hpos := Nat.pos_of_dvd_of_pos hv (show 0 < 2^(n i)-1 by omega)
    rw [← hT] at hpos
    exact Int.natAbs_pos.mp hpos
  have hy (i) : aeval d.x (P i) ≠ 0 := by
    have hN0 : (N i:ℂ) ≠ 0 := by exact_mod_cast hN i
    have h := Finset.prod_ne_zero_iff.mp
      (show (∏ j : Fin p, aeval (d.ζ^j.val*d.x) (P i)) ≠ 0 by
        rw [hprod]; exact mul_ne_zero hN0 (by positivity))
    simpa using h ⟨0,hp.out.pos⟩ (Finset.mem_univ _)
  have rot (j : Fin p) : ∃ σ : AutC, σ d.x = d.ζ^j.val*d.x := by
    have ht : (d.ζ^j.val)^p = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,d.hζ.pow_eq_one,one_pow]
    obtain ⟨σ,hσ,_⟩ := dyadic_twist_all ho ht d.hx d.hr
    exact ⟨σ,hσ⟩
  choose σ hσ using rot
  have hprod' (i) : (∏ j, σ j (aeval d.x (P i))) = (N i:ℂ)*(2:ℂ)^(s i) := by
    rw [← hprod]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hh (Q : ℤ[X]) : σ j (aeval d.x Q) = aeval (σ j d.x) Q := by
      induction Q using Polynomial.induction_on' with
      | add A B hA hB => rw [_root_.map_add,_root_.map_add,hA,hB,_root_.map_add]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    rw [hh,hσ]
  let S := Finset.univ.filter (fun i => e i ≠ 0 ∨ n i ≤ 20)
  let k := Fintype.card ↥S
  let r : Fin k ≃ ↥S := (Fintype.equivFin ↥S).symm
  let f (i : Fin k) := (r i).val
  have hin (i) : f i ∈ S := (r i).property
  have inj : Function.Injective f := fun _ _ h => r.injective (Subtype.ext h)
  have surj (i) (hi : i ∈ S) : ∃ j, f j = i := by
    refine ⟨r.symm ⟨i,hi⟩,?_⟩
    unfold f
    rw [r.apply_symm_apply]
  refine ⟨k,⟨⟨d.x,d.ζ,σ,β ∘ f,n ∘ f,fun i => G (f i),fun i => F (f i),P ∘ f,
    N ∘ f,s ∘ f,e ∘ f,J,c,d.hx,hx0,d.hr,d.hζ,hσ,
    fun i => hn (f i),fun i => hc (f i),fun i => hz (f i),
    fun i j h => inj (hsep (f i) (f j) h),?_,fun i => hP (f i),fun i => hN (f i),
    fun i => hy (f i),fun i => hT (f i),fun i => hprod' (f i),?_,?_,?_⟩⟩⟩
  · rintro y ⟨m,hm,h20,hmy,l,hl⟩
    have h60 : (y^2/2)^60 = 1 := by rw [hl,pow_mul,hmy,one_pow]
    obtain ⟨i,τ,hτ⟩ := hcover y h60
    have hi := orbit_mapped (hz i) τ
    rw [hτ] at hi
    have hle := (Nat.le_of_dvd hm (hi.dvd_of_pow_eq_one m hmy)).trans h20
    obtain ⟨j,hj⟩ := surj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hle⟩)
    exact ⟨j,τ,by rw [Function.comp_apply,hj,hτ]⟩
  · intro i h
    exact (Finset.mem_filter.mp (hin i)).2.resolve_right (not_le.mpr h)
  · obtain ⟨i,hi⟩ := hne
    have hne' : e i ≠ 0 := fun h => hi (by rw [h]; exact dvd_zero _)
    obtain ⟨j,hj⟩ := surj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hne'⟩)
    exact ⟨j,by rw [Function.comp_apply,hj]; exact hi⟩
  · rw [← he]
    have hsub : (∏ i ∈ S, aeval d.x (d.P i)^e i) = ∏ i, aeval d.x (d.P i)^e i := by
      refine Finset.prod_subset (Finset.subset_univ S) ?_
      intro i hi hn'
      have he0 : e i = 0 := by
        by_contra h
        exact hn' (Finset.mem_filter.mpr ⟨hi,Or.inl h⟩)
      rw [he0,zpow_zero]
    rw [← hsub]
    refine Finset.prod_bij (fun i _ => f i) (fun i _ => hin i)
      (fun _ _ _ _ h => inj h) ?_ ?_
    · intro i hi
      obtain ⟨j,hj⟩ := surj i hi
      exact ⟨j,Finset.mem_univ _,hj⟩
    · intro i _
      rw [Function.comp_apply,Function.comp_apply,matchP]

#print axioms Orbits.transformed
#print axioms Orbits.separate
#print axioms grid_orbits
end BBP.Prime13
end

-- PadicSign.lean
/-! The sign of the pth-power permutation on the seven distinguished orbits. -/
noncomputable section
namespace BBP.Prime13.Padic
open BBP.Plane Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def slotOrder : ℕ → ℕ
  | 1 => 1
  | 2 => 4
  | 3 => 12
  | 4 => 2
  | 5 => 6
  | 6 => 4
  | _ => 20

def slotNorm : ℕ → ℕ
  | 1 | 2 | 3 => 1
  | 4 | 5 => 3
  | _ => 5

theorem two_sign (p : ℕ) : chi p = 1 ∨ chi p = -1 := by
  unfold chi
  split <;> simp

theorem chi_square (p : ℕ) : (chi p : ℂ)^2 = 1 := by
  rcases two_sign p with h|h <;> simp [h]

private theorem half_neg {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z (2*m)) : z^m = -1 := by
  have h : (z^m)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,hz.pow_eq_one]
  rcases sq_eq_one_iff.mp h with h|h
  · have := Nat.le_of_dvd hm (hz.dvd_of_pow_eq_one m h)
    omega
  · exact h

private theorem mod_eight (z : ℂ) (hz : z^8 = 1) (m : ℕ) : z^m = z^(m%8) := by
  calc
    _ = z^(m%8+8*(m/8)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]

private theorem character {p : ℕ} (ho : Odd p) {z : ℂ} (hz : IsPrimitiveRoot z 8) :
    z^(p*119) - (z^(p*119))^3 = chi p * (z-z^3) := by
  have h4 := half_neg (by decide : 0 < 4) hz
  have hm : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by
    have := Nat.odd_iff.mp ho
    omega
  rw [← pow_mul,mod_eight z hz.pow_eq_one (p*119),mod_eight z hz.pow_eq_one (p*119*3)]
  rcases hm with h|h|h|h
  · rw [show p*119%8 = 7 by omega,show p*119*3%8 = 5 by omega]
    norm_num [chi,h]
    linear_combination (z^3-z)*h4
  · rw [show p*119%8 = 5 by omega,show p*119*3%8 = 7 by omega]
    norm_num [chi,h]
    linear_combination (z-z^3)*h4
  · rw [show p*119%8 = 3 by omega,show p*119*3%8 = 1 by omega]
    norm_num [chi,h]
  · rw [show p*119%8 = 1 by omega,show p*119*3%8 = 3 by omega]
    norm_num [chi,h]

theorem turn_sign {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) (ho : Odd p)
    {y : ℂ} (hy : (y^2/2)^60 = 1) :
    ∃ σ : AutC, σ (chi p * y) = turn p y := by
  let z := Complex.exp (2*Real.pi*Complex.I/(8:ℕ))
  have hz : IsPrimitiveRoot z 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  let b := z-z^3
  have hb : b^2 = 2 := by
    have h4 := half_neg (by decide : 0 < 4) hz
    unfold b
    linear_combination (z^2-2)*h4
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb;norm_num at hb
  have hc : p.Coprime 120 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 120) h
    have h' : ∀ m : Fin 121, 17 ≤ m.val → m.val.Prime → ¬ m.val ∣ 120 := by decide +kernel
    exact h' ⟨p,by omega⟩ h17 hp h
  obtain ⟨σ,hσ⟩ := aut_power_root (by decide : 0 < 120) (hc.mul_left (by decide : Nat.Coprime 119 120))
  have hs : σ b = chi p * b := by
    have hz' : z^120 = 1 := by rw [show 120 = 8*15 by decide,pow_mul,hz.pow_eq_one,one_pow]
    unfold b
    rw [_root_.map_sub,_root_.map_pow,hσ z hz',character ho hz]
  let u := y/b
  have hu : u^120 = 1 := by
    unfold u
    rw [show 120 = 2*60 by decide,pow_mul,div_pow,hb,hy]
  have hu' : σ u * u^p = 1 := by
    rw [hσ u hu,← pow_add,show p*119+p = 120*p by omega,pow_mul,hu,one_pow]
  have h0 : y ≠ 0 := by intro h;rw [h] at hy;norm_num at hy
  have he : y = b*u := by unfold u;rw [mul_div_cancel₀ _ hb0]
  have hpb : b^(p+1) = 2^((p+1)/2) := by
    rw [← hb,← pow_mul,show 2*((p+1)/2) = p+1 by have := Nat.odd_iff.mp ho;omega]
  refine ⟨σ,?_⟩
  rw [_root_.map_mul,_root_.map_intCast]
  unfold turn
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero p h0) (by positivity : ((2:ℂ)^((p+1)/2))⁻¹ ≠ 0))
  rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero p h0) (by positivity))]
  rw [← mul_assoc,← div_eq_mul_inv,div_eq_one_iff_eq (by positivity),he,
    _root_.map_mul,hs,mul_pow,← hpb,pow_succ']
  calc
    _ = (chi p : ℂ)^2 * (b*b^p) * (σ u * u^p) := by ring
    _ = _ := by rw [chi_square,hu',one_mul,mul_one]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.turn_sign
end

-- PadicSeed.lean
/-! Explicit representative roots of the seven reciprocal polynomials. -/
noncomputable section
namespace BBP.Prime13.Padic
open BBP.Plane Polynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def Q (l : ℕ) := pol ℤ (orbitFactor 1 l)

theorem seven_values (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 7) :
    (Q l).eval 0 = 1 ∧ ((Q l).eval 1).natAbs = slotNorm l ∧
    (Q l).natDegree ≤ (if 4 ∣ slotOrder l then 1 else 2) * (slotOrder l).totient := by
  have h : (Q l).natDegree ≤ (orbitFactor 1 l).length - 1 := pol_degree _
  refine ⟨?_,?_,h.trans ?_⟩
  · interval_cases l <;> norm_num [Q,pol,orbitFactor]
  · interval_cases l <;> norm_num [Q,pol,orbitFactor,slotNorm]
  · interval_cases l <;> decide +kernel

theorem seven_sign (p l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 7) (u : ℂ) :
    aeval u (pol ℤ (orbitFactor (chi p) l)) = aeval ((chi p : ℂ)*u) (Q l) := by
  rcases two_sign p with h|h <;> rw [h] <;> interval_cases l <;>
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat] <;> ring

private theorem neg_half {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z (2*m)) : z^m = -1 := by
  have h : (z^m)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,hz.pow_eq_one]
  rcases sq_eq_one_iff.mp h with h|h
  · have := Nat.le_of_dvd hm (hz.dvd_of_pow_eq_one m h)
    omega
  · exact h

private theorem nonminus {m n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n)
    (hm : 0 < m) (ht : 2*m < n) : z^m + 1 ≠ 0 := by
  intro h
  have h' : z^(2*m) = 1 := by
    rw [Nat.mul_comm,pow_mul,eq_neg_of_add_eq_zero_left h]
    norm_num
  exact ht.not_ge (Nat.le_of_dvd (by omega : 0 < 2*m) (hz.dvd_of_pow_eq_one _ h'))

private theorem seed_root (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 7) {y : ℂ}
    (hy : IsPrimitiveRoot (y^2/2) (slotOrder l)) (h0 : y ≠ 0) :
    aeval y⁻¹ (Q l) = 0 ∨ aeval (-y)⁻¹ (Q l) = 0 := by
  interval_cases l
  · have hh := hy.pow_eq_one
    norm_num [slotOrder] at hh
    left
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    field_simp
    linear_combination 2 * hh
  · have hh := neg_half (by decide : 0 < 2) hy
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    apply mul_eq_zero.mp
    field_simp
    linear_combination 4 * hh
  · have hh := neg_half (by decide : 0 < 6) hy
    have hd : (y^2/2)^4 - (y^2/2)^2 + 1 = 0 := by
      apply mul_right_cancel₀ (nonminus hy (by decide : 0 < 2) (by decide))
      linear_combination hh
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    apply mul_eq_zero.mp
    field_simp
    linear_combination 16 * hd
  · have hh := neg_half (by decide : 0 < 1) hy
    left
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    field_simp
    linear_combination 2 * hh
  · have hh := neg_half (by decide : 0 < 3) hy
    have hd : (y^2/2)^2 - (y^2/2) + 1 = 0 := by
      apply mul_right_cancel₀ (nonminus hy (by decide : 0 < 1) (by decide))
      linear_combination hh
    left
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    field_simp
    linear_combination 4 * hd
  · have hh := neg_half (by decide : 0 < 2) hy
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    apply mul_eq_zero.mp
    field_simp
    linear_combination 4 * hh
  · have hh := neg_half (by decide : 0 < 10) hy
    have hd : (y^2/2)^8 - (y^2/2)^6 + (y^2/2)^4 - (y^2/2)^2 + 1 = 0 := by
      apply mul_right_cancel₀ (nonminus hy (by decide : 0 < 2) (by decide))
      linear_combination hh
    norm_num [Q,pol,orbitFactor,_root_.map_ofNat]
    apply mul_eq_zero.mp
    field_simp
    linear_combination 256 * hd

theorem seed_exists (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 7) :
    ∃ y : ℂ, IsPrimitiveRoot (y^2/2) (slotOrder l) ∧ aeval y⁻¹ (Q l) = 0 := by
  have hn : 0 < slotOrder l := by interval_cases l <;> decide
  let z := Complex.exp (2*Real.pi*Complex.I/(slotOrder l:ℂ))
  have hz : IsPrimitiveRoot z (slotOrder l) := Complex.isPrimitiveRoot_exp _ hn.ne'
  obtain ⟨y,hy'⟩ := IsAlgClosed.exists_pow_nat_eq (2*z) (by decide : 0 < 2)
  have hy : IsPrimitiveRoot (y^2/2) (slotOrder l) := by
    rw [hy',mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact hz
  rcases seed_root l hl hl' hy (orbit_ne_zero hn hy) with h|h
  · exact ⟨y,hy,h⟩
  · exact ⟨-y,by rw [neg_sq];exact hy,h⟩

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.seven_values
#print axioms BBP.Prime13.Padic.seven_sign
#print axioms BBP.Prime13.Padic.seed_exists
end

-- PadicInterpolation.lean
/-! The size of a full orbit and the interpolation of its reciprocal polynomial. -/
noncomputable section
namespace BBP.Prime13.Padic
open BBP.Plane BBP.Plane.OrbitFactor Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
variable {β : ℂ} {n U V : ℕ} {ζ : ℂ}

private theorem double_points (F : OrbitFactor β)
    (hb : IsAlgebraic ℚ β) (he : (V:ℂ)*β^2 = U*ζ)
    (hz : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hu : 0 < U) (hv : 0 < V) (hUV : U*V = 2) (hn4 : ¬ 4 ∣ n) :
    2*n.totient ≤ F.points.card := by
  classical
  let P := primitiveRoots n ℂ
  let ρ (x : ℂ) := (V:ℂ) * x^2 / U
  have hn' : 0 < n := by omega
  have hu' : (U:ℂ) ≠ 0 := by positivity
  have hv' : (V:ℂ) ≠ 0 := by positivity
  have orig : ρ β = ζ := by unfold ρ; rw [he,div_eq_iff hu',mul_comm]
  have neg (x : ℂ) : ρ (-x) = ρ x := by simp [ρ]
  have act (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ℂ) : ρ (σ x) = σ (ρ x) := by simp [ρ]
  have closed (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ℂ) (hx : x ∈ F.points) : σ x ∈ F.points := by
    obtain ⟨τ,rfl⟩ := (F.mem_points hb x).mp hx
    exact (F.mem_points hb _).mpr ⟨τ.trans σ,rfl⟩
  have inP (x : ℂ) (hx : x ∈ F.points) : ρ x ∈ P := by
    obtain ⟨σ,rfl⟩ := (F.mem_points hb x).mp hx
    rw [act,orig]
    exact (mem_primitiveRoots hn').mpr (hz.map_of_injective σ.injective)
  have lifts (z : ℂ) (hz' : z ∈ P) : ∃ x ∈ F.points, ρ x = z := by
    obtain ⟨σ,rfl⟩ := root_transport hn' hz (isPrimitiveRoot_of_mem_primitiveRoots hz')
    exact ⟨σ β, (F.mem_points hb _).mpr ⟨σ,rfl⟩, by rw [act,orig]⟩
  choose! H Hmem Hρ using lifts
  have Hsq (z : ℂ) (hz' : z ∈ P) : (V:ℂ) * (H z)^2 = U*z := by
    rw [mul_comm (U:ℂ)]
    exact (div_eq_iff hu').mp (Hρ z hz')
  have Hinj : Set.InjOn H (↑P : Set ℂ) := by
    intro x hx y hy h
    rw [← Hρ x hx,h,Hρ y hy]
  have fibre (x y : ℂ) (h : ρ x = ρ y) : x = y ∨ x = -y := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply mul_left_cancel₀ hv'
    unfold ρ at h
    rw [div_eq_iff hu',div_mul_cancel₀ _ hu'] at h
    exact h
  by_cases hneg : -β ∈ F.points
  · have minus (x : ℂ) (hx : x ∈ F.points) : -x ∈ F.points := by
      obtain ⟨σ,rfl⟩ := (F.mem_points hb x).mp hx
      simpa using closed σ (-β) hneg
    have hsplit : F.points = P.image H ∪ P.image (fun z => -H z) := by
      ext x
      rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
      constructor
      · intro hx
        have h := inP x hx
        rcases fibre x (H (ρ x)) (Hρ _ h).symm with e | e
        · exact Or.inl ⟨_,h,e.symm⟩
        · exact Or.inr ⟨_,h,e.symm⟩
      · rintro (⟨z,h,rfl⟩ | ⟨z,h,rfl⟩)
        · exact Hmem z h
        · exact minus _ (Hmem z h)
    have hdis : Disjoint (P.image H) (P.image (fun z => -H z)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨z,hyz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hy
      have ew : z = w := by rw [← Hρ z hyz,← e,neg,Hρ w hw]
      subst w
      have ez : H z = 0 := by linear_combination (-1/2:ℂ) * e
      have hp := Hρ z hyz
      rw [ez] at hp
      exact (isPrimitiveRoot_of_mem_primitiveRoots hyz).ne_zero hn'.ne' (by simpa [ρ] using hp.symm)
    have hin : Set.InjOn (fun z => -H z) (↑P : Set ℂ) :=
      fun _ hx _ hy e => Hinj hx hy (neg_injective e)

    rw [hsplit,Finset.card_union_of_disjoint hdis,Finset.card_image_of_injOn Hinj,
      Finset.card_image_of_injOn hin,show P.card = n.totient from hz.card_primitiveRoots,two_mul]
  · have inj : Set.InjOn ρ (↑F.points : Set ℂ) := by
      intro x hx y hy h
      rcases fibre x y h with e|e
      · exact e
      obtain ⟨σ,rfl⟩ := (F.mem_points hb y).mp hy
      have h' := closed σ.symm x hx
      rw [e,map_neg,σ.symm_apply_apply] at h'
      exact (hneg h').elim
    have ha : ∀ z ∈ P, ∀ σ : AutC, H (σ z) = σ (H z) := by
      intro z h σ
      have hx := closed σ _ (Hmem z h)
      have hh := inP _ hx
      rw [act,Hρ z h] at hh
      apply inj (Hmem _ hh) hx
      rw [Hρ _ hh,act,Hρ z h]


    obtain ⟨m,_,hm⟩ := split_order_scaled hn (d:=2) (g:=1)
      (by decide) (by decide) (by simpa using hUV) H Hsq ha
    exact (hn4 ⟨m,hm⟩).elim

theorem point_lower (F : OrbitFactor β) (hz : IsPrimitiveRoot (β^2/2) n)
    (hn : 0 < n) :
    (if 4 ∣ n then 1 else 2) * n.totient ≤ F.points.card := by
  have hb := orbit_alg hn hz
  have he : ((1:ℕ):ℂ)*β^2 = ((2:ℕ):ℂ)*(β^2/2) := by push_cast; ring
  split
  · rw [one_mul]
    exact F.conjugate_count hb he hz hn (by decide)
  · exact double_points F hb he hz hn (by decide) (by decide) (by decide) (by assumption)

private theorem prod_degree (S : Finset ℂ) :
    (∏ y ∈ S, (1 - C y * X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    have h1 : (1 - C i * X).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_mul_le.trans (by omega)

theorem interpolate (F : OrbitFactor β) (hz : IsPrimitiveRoot (β^2/2) n)
    (hn : 0 < n) (P : ℤ[X]) (h0 : P.eval 0 = 1)
    (hd : P.natDegree ≤ (if 4 ∣ n then 1 else 2) * n.totient)
    (hr : aeval β⁻¹ P = 0) (u : ℂ) :
    aeval u P = ∏ y ∈ F.points, (1-y*u) := by
  classical
  let Q := P.map (algebraMap ℤ ℂ)
  let D := Q - ∏ y ∈ F.points, (1-C y * X)
  let S := F.points.image Inv.inv
  have hnz (y) (hy : y ∈ F.points) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (F.mem_points (orbit_alg hn hz) y).mp hy
    exact orbit_ne_zero hn (orbit_mapped hz σ)
  have hmem : (0:ℂ) ∉ S := by
    intro h
    obtain ⟨y,hy,h⟩ := Finset.mem_image.mp h
    exact inv_ne_zero (hnz y hy) h
  have hS : S.card = F.points.card := Finset.card_image_of_injective _ inv_injective
  have hD : D = 0 := by
    by_contra h
    have hs : (insert 0 S : Finset ℂ).val ≤ D.roots := by
      rw [Multiset.le_iff_subset (insert 0 S : Finset ℂ).nodup]
      intro z hz'
      rw [mem_roots h,IsRoot.def]
      rcases Finset.mem_insert.mp (show z ∈ insert 0 S from hz') with rfl|hz'
      · have hQ : Q.eval 0 = 1 := by
          rw [← _root_.map_zero (algebraMap ℤ ℂ)]
          unfold Q
          rw [eval_map_apply,h0,_root_.map_one]
        simp [D,hQ,eval_prod]
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz'
      have hQ : Q.eval y⁻¹ = 0 := by
        obtain ⟨σ,rfl⟩ := (F.mem_points (orbit_alg hn hz) y).mp hy
        unfold Q
        rw [eval_map]
        change aeval ((σ β)⁻¹) P = 0
        rw [← map_inv₀,aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
          aeval_algHom_apply,← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
          hr,_root_.map_zero]
      rw [show Inv.inv y = y⁻¹ from rfl]
      simp only [D,eval_sub,hQ,eval_prod,eval_one,eval_mul,eval_C,eval_X]
      rw [Finset.prod_eq_zero hy (by rw [mul_inv_cancel₀ (hnz y hy),sub_self]),sub_zero]
    have hl := Multiset.card_le_card hs
    rw [Finset.card_val,Finset.card_insert_of_notMem hmem,hS,
      ← (IsAlgClosed.splits D).natDegree_eq_card_roots] at hl
    have hu : D.natDegree ≤ F.points.card := (natDegree_sub_le _ _).trans
      (max_le (natDegree_map_le.trans (hd.trans (point_lower F hz hn))) (prod_degree _))
    omega
  have he := sub_eq_zero.mp hD
  have hv : Q.eval u = aeval u P := by unfold Q;rw [eval_map];rfl
  rw [← hv,he]
  simp [eval_prod]

theorem orbit_value (F : OrbitFactor β) (hz : IsPrimitiveRoot (β^2/2) n)
    (hn : 0 < n) (P : ℤ[X]) (h0 : P.eval 0 = 1)
    (hd : P.natDegree ≤ (if 4 ∣ n then 1 else 2) * n.totient)
    (hr : aeval β⁻¹ P = 0) : F.T = (P.eval 1).natAbs := by
  have hu : F.poly.leadingCoeff.natAbs = 1 := by
    obtain ⟨Q,hQ⟩ := dyadic_divides hz F
    have heq := congrArg Polynomial.leadingCoeff hQ
    rw [(monic_X_pow_sub_C _ (by positivity : 2*n ≠ 0)).leadingCoeff,leadingCoeff_mul] at heq
    have hh := congrArg Int.natAbs heq
    rw [Int.natAbs_mul,Int.natAbs_one] at hh
    exact Nat.dvd_one.mp ⟨_,hh⟩
  have he := orbit_at_int (orbit_alg hn hz) F 1
  have hp := interpolate F hz hn P h0 hd hr 1
  have hq : aeval (1:ℂ) P = ((P.eval 1:ℤ):ℂ) := by
    change eval₂ (algebraMap ℤ ℂ) 1 P = algebraMap ℤ ℂ (P.eval 1)
    rw [← eval_map_apply,_root_.map_one,eval_map]
  simp only [hq,mul_one] at hp
  simp only [Int.cast_one,← hp] at he
  have hh : F.poly.eval 1 = F.poly.leadingCoeff * P.eval 1 := by exact_mod_cast he
  unfold OrbitFactor.T
  rw [hh,Int.natAbs_mul,hu,one_mul]

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.point_lower
#print axioms BBP.Prime13.Padic.interpolate
#print axioms BBP.Prime13.Padic.orbit_value
end

-- ExtractPrimitive.lean
/-! Only one orbit has a norm divisible by the chosen prime.
The other orbit values are units at every vertex. The product
relation therefore forces this orbit to have constant valuation. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem primitive_valuation_control {p ℓ : ℕ} {ι : Type} [Fintype ι]
    (hp : p.Prime) (h17 : 17 ≤ p) (ho : Odd p) (d : Orbits p ι) (i : ι)
    (he : d.e i ≠ 0) (hl : ℓ.Prime) (h3 : 3 ≤ ℓ) (hc : ¬ℓ ∣ 2*d.n i)
    (hd : ℓ ∣ (d.F i).T) (hu : ∀ j, j ≠ i → ¬ℓ ∣ (d.F j).T) :
    ℓ = p ∧ ¬ℓ^2 ∣ (d.F i).T := by
  classical
  have : Fact ℓ.Prime := ⟨hl⟩
  obtain ⟨v,hv⟩ := place_exists ℓ
  have hV (j : ι) := dyadic_valuation hp ho d.hx d.hζ (d.hn j) (d.hz j) (d.hc j)
    (d.G j) (d.P j) (d.poly j) d.σ d.hσ (d.N j) (d.s j) (d.hN j) (d.prod j) v hv hl h3
  have zero (j : ι) (hj : j ≠ i) (k : Fin p) : v.v (d.σ k (aeval d.x (d.P j))) = 0 := by
    have hsum := (hV j).2.1
    rw [d.norm,Nat.factorization_eq_zero_of_not_dvd (hu j hj),Nat.cast_zero] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => (hV j).1 m)).mp hsum k (Finset.mem_univ _)
  obtain ⟨k,hk⟩ := (hV i).2.2 hc
  have hlim (m : Fin p) : v.v (d.σ m (aeval d.x (d.P i))) ≤ fibreDistance p ℓ := by
    have vz := congrArg v.v d.hζ.pow_eq_one
    rw [v.power (d.hζ.ne_zero hp.ne_zero),v.one] at vz
    have vz' := (mul_eq_zero.mp vz).resolve_left (by exact_mod_cast hp.ne_zero)
    have vx (j : Fin p) : v.v (d.σ j d.x) = v.v d.x := by
      rw [d.hσ,v.mul _ _ (pow_ne_zero _ (d.hζ.ne_zero hp.ne_zero)) d.hx0,
        v.power (d.hζ.ne_zero hp.ne_zero),vz',mul_zero,zero_add]
    have hyp := no_lone_hit (fun j => aeval d.x (d.P j)) d.hy d.e d.c d.J d.rel i he
      (d.σ m) (d.σ k) v d.hx0 ((vx m).trans (vx k).symm)
      (fun j hj => (zero j hj m).trans (zero j hj k).symm)
    exact hyp.le.trans hk
  have hlt : (((d.F i).T).factorization ℓ : ℝ) ≤ p * fibreDistance p ℓ := by
    rw [← d.norm,← (hV i).2.1]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlim j)
  have ht : 0 < (d.F i).T := by rw [← d.norm]; exact Int.natAbs_pos.mpr (d.hN i)
  have hpos : 1 ≤ ((d.F i).T).factorization ℓ :=
    (valuation_iff ht ℓ hl 1).mpr (by simpa using hd)
  obtain ⟨hℓ,h1⟩ := simple_of_sum hp (by omega) hpos hlt
  refine ⟨hℓ,?_⟩
  intro h
  have h2 := (valuation_iff ht ℓ hl 2).mpr h
  omega

#print axioms primitive_valuation_control
end BBP.Prime13
end

-- ExtractIsolation.lean
/-!
# Isolation of one active sector

The character projection supplies both the sector and the grid. If the
support is not real, take an active orbit of greatest order, so a reducing
place sees no other fibre. The valuation of every endpoint of that orbit
is then bounded by the distance between any two of its p lifts.
-/
noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform BBP.Plane ActiveFibre
set_option maxHeartbeats 2400000

theorem isolation_step {p a : ℕ} {W : ℝ} (hp : p.Prime) (h17 : 17 ≤ p)
    (ha : 0 < a) (hap : a < p) (hw : W ∈ sineSpace p) (hw0 : W ≠ 0) :
    IsolationStep p a W := by
  intro D N C hD hN hs
  obtain ⟨U,V,r,B,E,M,A,hr,hrp,hv,hu,hc,hB,hE,hsec,hm,he,hA,h⟩ :=
    extract_sector hp h17 ha hap hw hw0 hD hN hs
  refine ⟨U,V,r,B,E,M,D,A,hr,hrp,hv,hu,hc,hB,hE,hsec,?_,hm,he,hA,h⟩
  by_cases real : ∀ α : ℂ, α^(M*p) = (D:ℂ)⁻¹ → rawWeight (M*p) A α ≠ 0 →
      (α^p)^2 = (V:ℂ)/U
  · exact Or.inr (RealSupport.real_from_support hp (hp.odd_of_ne_two (by omega))
      hw hw0 hv hu hr hrp hm hD hA h real)
  push Not at real
  obtain ⟨ε,hε,hε',hε''⟩ := real
  have hU := hv.trans hu
  obtain ⟨α,n,hα,hn,hz,hmax⟩ := ActiveFibre.maximal hp.pos hm hD hU hv he
    (show ∃ x, hits D (M*p) A x ∧ (x^p)^2 ≠ (V:ℂ)/U from ⟨ε,⟨hε,hε'⟩,hε''⟩)
  let β := (α^p)⁻¹
  have hz' : IsPrimitiveRoot (β^2/((U:ℂ)/V)) n := hz
  refine Or.inl (placeCase_of_cap hp (by omega) hn hU hv hc hz' ?_)
  intro σ δ hd v ℓ hvℓ hl huℓ hvℓ' ho h2
  have hδ := transported hp hrp hm hD hA hα σ hd
  have hpow : ((σ β)^2/((U:ℂ)/V))^n = 1 := by
    simpa only [map_pow,map_div₀,map_natCast,map_one] using congrArg σ hz'.pow_eq_one
  have hunit := endpoint_unit hp.pos (by omega : 0 < n) hU hv hvℓ huℓ hvℓ' hpow hd
  have hvl : v.v p = if ℓ = p then 1 else 0 := by
    rw [hvℓ p hp.ne_zero,hp.factorization]
    by_cases hq : ℓ = p
    · subst ℓ
      simp
    · simp [hq]
  have hn' := Nat.mul_pos hm hp.pos
  refine single_cap hp hr hrp hm hD hA hδ v hvl hunit
    (fun t z ht hz => grid_valuation hn' hD hz ht hp.pos hw h v) ?_
  intro hit x hx hne
  obtain ⟨m,hm',hx'⟩ := order_data hU hv hm he hx.1
  have hγ : (((x^p)⁻¹)^2/((U:ℂ)/V))^m = 1 := hx'.pow_eq_one
  have he' : x^p = ((x^p)⁻¹)⁻¹ := (inv_inv _).symm
  have hxunit := endpoint_unit hp.pos hm' hU hv hvℓ huℓ hvℓ' hγ he'
  obtain ⟨hx0,hx1⟩ := ActiveFibre.grid_unit hn' hD hx.1
  apply le_antisymm _ (v.nonneg hx0 hx1 hxunit)
  by_contra! hpos
  have hmmax : n ∣ m → m = n := fun hdvd =>
    le_antisymm (hmax x m hx hm' hx') (Nat.le_of_dvd hm' hdvd)
  have eq := unique_active hp.pos (by omega : 0 < n) hm' hU hv hvℓ hl huℓ hvℓ' ho h2
    hpow hγ hmmax hd he' hit hpos
  exact hne (by rw [hd,← eq,inv_inv])

#print axioms isolation_step
end BBP.Prime13
end

-- PadicSlots.lean
/-! The distinguished slots, including the permutation by the quadratic character. -/
noncomputable section
namespace BBP.Prime13.Padic
open BBP.Plane Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

private theorem agree_poly {P R : ℤ[X]} (h : ∀ u : ℂ, u ≠ 0 → aeval u P = aeval u R) :
    P = R := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  apply Polynomial.funext
  intro z
  rw [eval_mul,eval_X,eval_mul,eval_X]
  by_cases h0 : z = 0
  · simp [h0]
  have hh := h z (by exact_mod_cast h0)
  have ev (A : ℤ[X]) : aeval (z:ℂ) A = ((A.eval z:ℤ):ℂ) := by
    change eval₂ (algebraMap ℤ ℂ) (algebraMap ℤ ℂ z) A = algebraMap ℤ ℂ (A.eval z)
    rw [← eval_map_apply,eval_map]
  rw [ev,ev] at hh
  exact congrArg (fun a : ℤ => z*a) (by exact_mod_cast hh : P.eval z = R.eval z)

private theorem zero_conj {a b : ℂ} (σ : AutC) (he : σ a = b)
    (P : ℤ[X]) (hz : aeval b⁻¹ P = 0) : aeval a⁻¹ P = 0 := by
  apply σ.injective
  change σ.toRingEquiv.toRingHom (aeval a⁻¹ P) = σ 0
  rw [map_eval,_root_.map_zero]
  change aeval (σ (a⁻¹)) P = 0
  rw [map_inv₀,he,hz]

variable {p : ℕ} {ι : Type}

theorem slots_exist (hp : p.Prime) (h17 : 17 ≤ p) (ho : Odd p)
    (β : ι → ℂ) (n : ι → ℕ) (G : ∀ i, OrbitFactor (β i))
    (F : ∀ i, OrbitFactor (turn p (β i))) (P : ι → ℤ[X])
    (hz : ∀ i, IsPrimitiveRoot ((β i)^2/2) (n i))
    (hn : ∀ i, 0 < n i)
    (cover : ∀ y : ℂ, (∃ m : ℕ, 0 < m ∧ m ≤ 20 ∧ (y^2/2)^m = 1 ∧ m ∣ 60) →
      ∃ i, ∃ σ : AutC, σ (β i) = y)
    (hP : ∀ i, ∀ u : ℂ, u ≠ 0 → aeval u (P i) = ∏ y ∈ (G i).points, (1-y*u))
    (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 7) :
    ∃ i, n i = slotOrder l ∧ (F i).T = slotNorm l ∧ P i = pol ℤ (orbitFactor (chi p) l) := by
  obtain ⟨y,hy,hr⟩ := seed_exists l hl hl'
  let w := (chi p:ℂ)
  let z := w*y
  have ww : w*w = 1 := (pow_two w).symm.trans (chi_square p)
  have wz : w*z = y := by unfold z;rw [← mul_assoc,ww,one_mul]
  have hw : w⁻¹ = w := by rcases two_sign p with h|h <;> simp [w,h]
  have hwz : IsPrimitiveRoot (z^2/2) (slotOrder l) := by
    unfold z
    rw [mul_pow,show w^2 = 1 from chi_square p,one_mul]
    exact hy
  have h60 : (z^2/2)^60 = 1 := by
    obtain ⟨a,ha⟩ := (show slotOrder l ∣ 60 by interval_cases l <;> decide)
    rw [ha,pow_mul,hwz.pow_eq_one,one_pow]
  obtain ⟨i,σ,hi⟩ := cover z
    ⟨slotOrder l,by interval_cases l <;> decide,by interval_cases l <;> decide,
      hwz.pow_eq_one,by interval_cases l <;> decide⟩
  have hh := orbit_mapped (hz i) σ
  rw [hi] at hh
  have hni : n i = slotOrder l := hh.eq_orderOf.trans hwz.eq_orderOf.symm
  have ht := hz i
  rw [hni] at ht
  have hn' := hn i
  rw [hni] at hn'
  obtain ⟨h0,hv,hd⟩ := seven_values l hl hl'
  refine ⟨i,hni,?_,?_⟩
  · obtain ⟨τ,hτ⟩ := turn_sign hp h17 ho h60
    have he : (σ.trans τ.symm) (turn p (β i)) = y := by
      change τ.symm (σ (turn p (β i))) = _
      rw [turn_map,hi,← hτ,τ.symm_apply_apply]
      exact wz
    have hyt := orbit_mapped hy (σ.trans τ.symm).symm
    rw [← he,AlgEquiv.symm_apply_apply] at hyt
    rw [orbit_value (F i) hyt hn' (Q l) h0 hd (zero_conj _ he _ hr),hv]
  · let B := pol ℤ (orbitFactor (chi p) l)
    have h0' : B.eval 0 = 1 := by
      unfold B
      interval_cases l <;> norm_num [orbitFactor,pol]
    have hd' : B.natDegree ≤ (if 4 ∣ slotOrder l then 1 else 2) * (slotOrder l).totient := by
      apply (pol_degree _).trans
      rcases two_sign p with h|h <;> rw [h] <;> interval_cases l <;> decide +kernel
    have hβ : aeval (β i)⁻¹ B = 0 := by
      apply zero_conj σ hi
      unfold B
      rw [seven_sign p l hl hl',show (chi p:ℂ) * z⁻¹ = y⁻¹ by
        change w * (w*y)⁻¹ = y⁻¹
        rw [mul_inv,hw,← mul_assoc,ww,one_mul],hr]
    exact agree_poly fun u hu => (hP i u hu).trans (interpolate (G i) ht hn' B h0' hd' hβ u).symm

end BBP.Prime13.Padic
#print axioms BBP.Prime13.Padic.slots_exist
end

-- SignedNorm.lean
/-! Sum the local values over the p rotated identities. Signs of
the integral conjugate norms disappear before reduction modulo p. -/
noncomputable section
namespace BBP.Prime13
open Polynomial BBP.Plane
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem rational_value {ℓ : ℕ} (v : LocalValue)
    (hv : ∀ m : ℕ, m ≠ 0 → v.v m = (m.factorization ℓ : ℝ))
    (c : ℚ) (hc : (c:ℂ) ≠ 0) : ∃ u : ℤ, v.v (c:ℂ) = (u:ℝ) := by
  have hd : (c.den:ℂ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have he : (c:ℂ)*c.den = c.num := by
    have h := (div_eq_iff (by exact_mod_cast c.den_ne_zero : (c.den:ℚ) ≠ 0)).mp (Rat.num_div_den c)
    exact_mod_cast h.symm
  have hn : c.num ≠ 0 := by
    intro h
    exact mul_ne_zero hc hd (by rw [he,h,Int.cast_zero])
  have ha : v.v (c.num.natAbs:ℂ) = v.v (c.num:ℂ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_eq_max_neg]
    rcases le_total (-c.num) c.num with hh|hh
    · rw [max_eq_left hh]
    · rw [max_eq_right hh,Int.cast_neg,v.neg]
  have h := congrArg v.v he
  rw [v.mul _ _ hc hd,← ha,hv c.num.natAbs (Int.natAbs_pos.mpr hn).ne',hv c.den c.den_ne_zero] at h
  refine ⟨(c.num.natAbs.factorization ℓ:ℤ) - c.den.factorization ℓ,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,eq_sub_iff_add_eq,h]

theorem Orbits.congruence {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι]
    (D : Orbits p ι) (_ho : Odd p) (ℓ : ℕ) (hl : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    ∑ i, (D.e i : ZMod p) * ((D.F i).T.factorization ℓ : ZMod p) = 0 := by
  classical
  have : Fact ℓ.Prime := ⟨hl⟩
  obtain ⟨v,hv⟩ := place_exists ℓ
  have hn : (D.c:ℂ) ≠ 0 := by
    intro h0
    have hh : (∏ j, aeval D.x (D.P j) ^ D.e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (D.hy j))
    exact hh (by rw [D.rel,h0,zero_mul])
  obtain ⟨u,hu⟩ := rational_value v hv D.c hn
  have h2 : ¬ ℓ ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hv2 : v.v 2 = 0 := by
    simpa [Nat.factorization_eq_zero_of_not_dvd h2] using hv 2 (by decide)
  have unit (s : AutC) : v.v (s D.x) = 0 := by
    have h := congrArg v.v (congrArg s D.hx)
    rw [_root_.map_pow,map_inv₀,_root_.map_pow,_root_.map_ofNat,
      v.power ((_root_.map_ne_zero s).mpr D.hx0),v.inv (by positivity),
      v.power (by norm_num : (2:ℂ) ≠ 0),hv2,mul_zero,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.out.ne_zero)
  let Y := fun i => aeval D.x (D.P i)
  have eq (s : AutC) : ∑ j, (D.e j:ℝ)*v.v (s (Y j)) = (u:ℝ) := by
    have hh := congrArg s D.rel
    simp only [map_prod,map_zpow₀,_root_.map_mul,map_ratCast] at hh
    have h := congrArg v.v hh
    rw [v.prod _ _ (fun j _ => zpow_ne_zero _ ((_root_.map_ne_zero s).mpr (D.hy j))),
      v.mul _ _ hn (zpow_ne_zero _ ((_root_.map_ne_zero s).mpr D.hx0)),
      v.ipow ((_root_.map_ne_zero s).mpr D.hx0),unit,mul_zero,add_zero,hu] at h
    simpa only [fun j => v.ipow ((_root_.map_ne_zero s).mpr (D.hy j)) (D.e j)] using h
  have hval (i) : ∑ j, v.v (D.σ j (Y i)) = ((D.F i).T.factorization ℓ : ℝ) := by
    rw [← D.norm]
    exact DyadicPlace.valuation_norm _ _ _ (D.hN i) (D.prod i) v hv h3
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq (D.σ j))
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [← Finset.mul_sum,hval] at he
  have hz : ∑ i, D.e i * ((D.F i).T.factorization ℓ : ℤ) = (p:ℤ)*u := by exact_mod_cast he
  have ht := congrArg (fun a : ℤ => (a:ZMod p)) hz
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] using ht

#print axioms Orbits.congruence
end BBP.Prime13
end

-- PadicFinal.lean
/-! The local obstruction for the actual family of conjugate polynomials. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι]

theorem Orbits.bound (D : Orbits p ι) (ho : Odd p) (h17 : 17 ≤ p)
    (maximal : ∀ i, 20 < D.n i → (∀ j, D.n i ∣ D.n j → D.n i = D.n j) →
      ∀ ℓ, PrimAt (D.n i) (D.F i).T ℓ → ℓ = p)
    (hsimple : ∀ i, D.e i ≠ 0 → p ∣ (D.F i).T → ¬p^2 ∣ (D.F i).T) :
    p ≤ 13 := by
  classical
  have pos (i) : 0 < (D.F i).T := by
    rw [← D.norm i]
    exact Int.natAbs_pos.mpr (D.hN i)
  have rows := Padic.slots_exist hp.out h17 ho D.β D.n D.G D.F D.P D.hz D.hn D.cover D.poly
  obtain ⟨a,ha,ta,pa⟩ := rows 1 (by decide) (by decide)
  obtain ⟨d,hd,td,pd⟩ := rows 2 (by decide) (by decide)
  obtain ⟨g,hg,tg,pg⟩ := rows 3 (by decide) (by decide)
  obtain ⟨b,hb,tb,pb⟩ := rows 4 (by decide) (by decide)
  obtain ⟨e,he,te,pe⟩ := rows 5 (by decide) (by decide)
  obtain ⟨c,hc,tc,pc⟩ := rows 6 (by decide) (by decide)
  obtain ⟨h,hh,th,ph⟩ := rows 7 (by decide) (by decide)
  obtain ⟨i,hi⟩ := D.hne
  let Y : OrbitData p ι :=
    { n := D.n, T := fun j => (D.F j).T, ν := fun j l => (D.F j).T.factorization l,
      e := fun j => D.e j, β := fun j => turn p (D.β j), F := D.F,
      pos := D.hn, prim := D.transformed ho, norm := fun _ => rfl,
      separate := D.separate ho, A := a, D := d, G := g, B := b, E := e, C := c, H := h,
      rowA := ⟨ha,ta⟩, rowD := ⟨hd,td⟩, rowG := ⟨hg,tg⟩, rowB := ⟨hb,tb⟩,
      rowE := ⟨he,te⟩, rowC := ⟨hc,tc⟩, rowH := ⟨hh,th⟩,
      val_iff := fun j => valuation_iff (pos j), maximal := maximal,
      congr := D.congruence ho,
      minimal := ⟨i,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi⟩ }
  obtain ⟨b₀,L,R,u,c₀,hb₀,hL,hR,hu⟩ := Padic.from_orbit h17 ho D.hζ D.hx D.hr Y D.σ
    D.P D.N D.s D.norm D.prod D.hy D.e (fun _ => rfl) D.J D.c D.rel hsimple
  apply orbit_product_bound Y b₀ hb₀ L hL _ (fun _ => AdjoinRoot.mk_eq_zero)
    R _ D.e (fun _ => rfl) (-D.J) u c₀ hu
  intro l hl hl'
  have listed : Y.toNormData.Listed (slot Y.toNormData l) := by
    interval_cases l <;> simp [slot,NormData.Listed]
  have key : D.P (slot Y.toNormData l) = pol ℤ (orbitFactor (chi p) l) := by
    interval_cases l
    · exact pa
    · exact pd
    · exact pg
    · exact pb
    · exact pe
    · exact pc
    · exact ph
  rw [hR _ listed,key,pol_map]

#print axioms Orbits.bound
end BBP.Prime13
end

-- PrimeBound.lean
/-!
# Section 11. The upper bound for prime orders

The proof starts from a nonzero sine multiplier and a convergent BBP
evaluation. It constructs the supported block, then the orbit product
and its local reduction. No trace presentation or local datum is a
parameter of the final statements.
-/

noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform BBP.Plane
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p a : ℕ} {W : ℝ} {ι : Type} [Fintype ι]

namespace Orbits

private theorem order_dvd (d : Orbits p ι) (ho : Odd p) {ℓ : ℕ}
    (i : ι) (h : ℓ ∣ (d.F i).T) : orderOf (2:ZMod ℓ) ∣ d.n i := by
  have h0 := h.trans (orbit_divides (d.F i) (d.transformed ho i))
  have he := (ZMod.natCast_eq_zero_iff _ ℓ).mpr h0
  rw [Nat.cast_sub (by have := one_lt_pow₀ (by decide : (1:ℕ) < 2) (d.hn i).ne'; omega),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at he
  exact orderOf_dvd_of_pow_eq_one he

/-- A prime dividing its own local norm cannot be imprimitive, because
the prime-to-p phase order has no p factor. -/
theorem at_self (d : Orbits p ι) (hp : p.Prime) (ho : Odd p) (h17 : 17 ≤ p)
    (i : ι) (h : p ∣ (d.F i).T) : PrimAt (d.n i) (d.F i).T p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp,by omega,h,?_⟩
  let m := orderOf (2:ZMod p)
  obtain ⟨r,hr⟩ := d.order_dvd ho i h
  change d.n i = m*r at hr
  have hpos := d.hn i
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro hz;rw [hz,zero_mul] at hr;omega)
  by_cases h1 : r = 1
  · rw [hr,h1,mul_one]
  have hq : OrderQuotients 2 1 (d.n i) (d.F i).T := by
    apply (d.F i).orderQuotients (by decide) _ (d.transformed ho i)
    push_cast
    ring
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hr;omega)
  have ht := (show (p:ℤ) ∣ ((d.F i).T:ℤ) by exact_mod_cast h).trans
    (hq m r hm (by omega) hr)
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ht
  have hm1 : (2:ZMod p)^m = 1 := pow_orderOf_eq_one _
  have hz : (r:ZMod p) = 0 := by simpa [hm1] using hu
  have hd : p ∣ d.n i := by rw [hr]; exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff r p).mp hz) _
  exact (hp.coprime_iff_not_dvd.mp (d.hc i) hd).elim

theorem max_prime (d : Orbits p ι) (hp : p.Prime) (ho : Odd p) (h17 : 17 ≤ p)
    (i : ι) (h20 : 20 < d.n i) (hm : ∀ j, d.n i ∣ d.n j → d.n i = d.n j)
    (ℓ : ℕ) (h : PrimAt (d.n i) (d.F i).T ℓ) : ℓ = p := by
  have hℓ := h.1
  have h3 := h.2.1
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 : ¬ ℓ ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd;omega
  have hc : ¬ ℓ ∣ 2*d.n i := by
    have h2' : (2 : ZMod ℓ) ≠ 0 := fun he => h2 ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using he))
    have hs := Nat.le_of_dvd (by omega : 0 < ℓ - 1)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2'))
    rw [← h.2.2.2] at hs
    intro hd
    have := Nat.le_of_dvd (d.hn i) ((hℓ.dvd_mul.mp hd).resolve_left h2)
    omega
  refine (primitive_valuation_control hp h17 ho d i (d.active i h20) hℓ h3 hc h.2.2.1 ?_).1
  intro j hji hd
  have hdiv := d.order_dvd ho j hd
  rw [← h.2.2.2] at hdiv
  have hph := d.transformed ho j
  rw [← hm j hdiv] at hph
  exact hji (d.separate ho i j
    (primitive_orbit_unique (d.F i) (d.F j) (d.hn i) (d.transformed ho i) hph h hd)).symm

theorem simple_self (d : Orbits p ι) (hp : p.Prime) (ho : Odd p) (h17 : 17 ≤ p)
    (i : ι) (he : d.e i ≠ 0) (hd : p ∣ (d.F i).T) : ¬ p^2 ∣ (d.F i).T := by
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
  have hc : ¬ p ∣ 2*d.n i := fun h =>
    hp.coprime_iff_not_dvd.mp (d.hc i) ((hp.dvd_mul.mp h).resolve_left h2)
  refine (primitive_valuation_control hp h17 ho d i he hp (by omega) hc hd ?_).2
  intro j hji hj
  have h := d.at_self hp ho h17 i hd
  have eq := h.2.2.2.trans (d.at_self hp ho h17 j hj).2.2.2.symm
  have hph := d.transformed ho j
  rw [← eq] at hph
  exact hji (d.separate ho i j
    (primitive_orbit_unique (d.F i) (d.F j) (d.hn i) (d.transformed ho i) hph h hj)).symm

theorem prime_bound (d : Orbits p ι) (hp : p.Prime) (ho : Odd p) (h17 : 17 ≤ p) :
    p ≤ 13 := by
  have : Fact p.Prime := ⟨hp⟩
  exact d.bound ho h17 (d.max_prime hp ho h17) (d.simple_self hp ho h17)
end Orbits

theorem grid_prime_bound (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hap : a < p)
    (hw : W ∈ sineSpace p) (hw0 : W ≠ 0) (hg : Grid p a W) : p ≤ 13 := by
  by_cases h17 : 17 ≤ p
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,⟨d⟩⟩ := grid_orbits ho ha hap hw hw0 h17 hg
    exact d.prime_bound hp ho h17
  · by_contra! h
    have hlt : p < 17 := by omega
    interval_cases p <;> exact absurd hp (by decide)

/-- Any finite rational combination of signed dyadic blocks. -/
theorem signed_prime_bound (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hap : a < p)
    (hw : W ∈ sineSpace p) (hw0 : W ≠ 0)
    {κ : Type*} (I : Finset κ) (w : κ → ℚ) (x : κ → ℝ)
    (h : ∀ i ∈ I, ∃ (L k : ℕ) (B : ℚ) (A : ℕ → ℚ),
      0 < L ∧ 0 < k ∧ |B| = 2^k ∧ HasSum (term 1 B L A) (x i))
    (he : (∑ i ∈ I, (w i : ℝ)*x i) = target p a W) : p ≤ 13 :=
  grid_prime_bound hp ho ha hap hw hw0 (signed_grid hp.pos hw I w x h he)

/-- One signed rational base of arbitrary length with rational coefficients. -/
theorem single_prime_bound (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hap : a < p)
    (hw : W ∈ sineSpace p) (hw0 : W ≠ 0)
    (B : ℚ) (N : ℕ) (A : ℕ → ℚ) (hB : 1 < |B|) (hN : 0 < N)
    (hs : HasSum (term 1 B N A) (target p a W)) : p ≤ 13 := by
  by_cases h17 : 17 ≤ p
  · exact grid_prime_bound hp ho ha hap hw hw0 (grid_of_isolated hp h17 ha hap
      (isolation_step hp h17 ha hap hw hw0 B N A hB hN hs))
  · by_contra! h
    have hlt : p < 17 := by omega
    interval_cases p <;> exact absurd hp (by decide)

#print axioms Orbits.at_self
#print axioms Orbits.max_prime
#print axioms Orbits.simple_self
#print axioms Orbits.prime_bound
#print axioms grid_prime_bound
#print axioms signed_prime_bound
#print axioms single_prime_bound
end BBP.Prime13
end

#eval Lean.versionString
#check True.intro
