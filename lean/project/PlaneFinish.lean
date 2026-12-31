import SharpBasis

-- Cosets.lean
/-!
# The signed phase sieve for the quadratic plane

Section 13.3, Steps 3 and 4. For a phase ζ_M^j, the contracted phase
is ζ_M^(dj). We store that image by the pair (d, dj mod M). The input
to the sieve is precisely the four *signed* lists of the support lemma.
The valuation and field exclusions enter `contracted` as explicit hypotheses.
-/

namespace BBP.Plane

inductive Radix where
  | two | three | threeHalves | fourThirds
  deriving DecidableEq

def M : Radix → ℕ
  | .two => 120
  | .three => 12
  | .threeHalves => 24
  | .fourThirds => 12

theorem M_pos (c : Radix) : 0 < M c := by cases c <;> decide

def representatives : Radix → List ℕ
  | .two => [0, 3, 5, 10, 15, 21, 27, 30, 35, 45, 50, 51, 60]
  | .three => [0, 1, 3, 6]
  | .threeHalves => [0, 1, 5, 12]
  | .fourThirds => [0, 1, 6]

def phases (c : Radix) : List ℕ :=
  let s := representatives c
  (s ++ s.map (fun j => (M c - j) % M c)).eraseDups

def FullCoset (c : Radix) (d j : ℕ) : Prop :=
  0 < d ∧ d ∣ M c ∧ j < M c ∧
    ∀ t < d, (j + t * (M c / d)) % M c ∈ phases c

theorem phase_mem {c : Radix} {d j : ℕ} (h : FullCoset c d j) : j ∈ phases c := by
  simpa only [zero_mul, add_zero, Nat.mod_eq_of_lt h.2.2.1] using h.2.2.2 0 h.1

def orderSq (c : Radix) (j : ℕ) : ℕ := M c / Nat.gcd (M c) (2 * j)

def orders : Radix → List ℕ
  | .two => [1, 2, 4, 6, 12, 20]
  | .three => [1, 2, 6]
  | .threeHalves => [1, 12]
  | .fourThirds => [1, 6]

-- Verify the reduced fraction 4j/M = u/n with u odd and n = ord(η²)/2.
private def phaseTest (c : Radix) (j : ℕ) : Bool :=
  let n := orderSq c j / 2
  let u := 4 * j * n / M c
  decide (orderSq c j ∈ orders c ∧
    (1 < orderSq c j → 0 < n ∧ 4 * j * n = M c * u ∧ Nat.Coprime n u ∧ u % 2 = 1))

private theorem phases_checked (c : Radix) : (phases c).all (phaseTest c) = true := by
  cases c <;> decide +kernel

theorem possible_orders {c : Radix} {j : ℕ} (h : FullCoset c 1 j) :
    orderSq c j ∈ orders c := by
  have ht := List.all_eq_true.mp (phases_checked c) j (phase_mem h)
  unfold phaseTest at ht
  exact (of_decide_eq_true ht).1

/-- The signed-grid equation is 4jb = Me, where the sign is (-1)^e.
The argument is valid for arbitrarily large exponents b. -/
theorem signed_order {c : Radix} {d j b e : ℕ} (h : FullCoset c d j)
    (hord : 1 < orderSq c j) (hs : 4 * j * b = M c * e) :
    ∃ k : ℕ, b = (orderSq c j / 2) * k ∧ (-1 : ℚ) ^ e = (-1 : ℚ) ^ k := by
  let n := orderSq c j / 2
  let u := 4 * j * n / M c
  have ht := List.all_eq_true.mp (phases_checked c) j (phase_mem h)
  unfold phaseTest at ht
  have hu : 0 < n ∧ 4 * j * n = M c * u ∧ Nat.Coprime n u ∧ u % 2 = 1 :=
    (of_decide_eq_true ht).2 hord
  obtain ⟨hn, hrat, hcop, hodd⟩ := hu
  have he : n * e = u * b := by
    apply Nat.eq_of_mul_eq_mul_left (M_pos c)
    calc
      M c * (n * e) = (M c * e) * n := by ac_rfl
      _ = (4 * j * b) * n := by rw [hs]
      _ = (4 * j * n) * b := by ac_rfl
      _ = M c * (u * b) := by rw [hrat, Nat.mul_assoc]
  have hdiv : n ∣ b := hcop.dvd_of_dvd_mul_left ⟨e, he.symm⟩
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, hk, ?_⟩
  have heq : e = u * k := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [he, hk]
    ac_rfl
  have huodd : (-1 : ℚ) ^ u = -1 := by
    have ha : u = 2 * (u / 2) + 1 := by omega
    rw [ha, pow_succ, pow_mul]
    norm_num
  rw [heq, pow_mul, huodd]

-- The complete finite enumeration. No bound on the input length is imposed.
private def divisorsAboveOne (c : Radix) : List ℕ :=
  (List.range (M c + 1)).filter (fun d => decide (1 < d ∧ d ∣ M c))

private def allShifts (c : Radix) (d j : ℕ) : Bool :=
  (List.range d).all (fun t => decide ((j + t * (M c / d)) % M c ∈ phases c))

def survivors (c : Radix) : List (ℕ × ℕ) :=
  (divisorsAboveOne c).flatMap (fun d =>
    ((phases c).filter (allShifts c d)).map (fun j => (d, j)))

theorem survivor_mem {c : Radix} {d j : ℕ} (h : FullCoset c d j) (hd : 1 < d) :
    (d, j) ∈ survivors c := by
  refine List.mem_flatMap.mpr ⟨d, ?_, ?_⟩
  · have hdle := Nat.le_of_dvd (M_pos c) h.2.1
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le hdle), decide_eq_true ⟨hd, h.2.1⟩⟩
  · refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨phase_mem h, ?_⟩, rfl⟩
    apply List.all_eq_true.mpr
    intro t ht
    exact decide_eq_true (h.2.2.2 t (List.mem_range.mp ht))

def images (c : Radix) : List (ℕ × ℕ) :=
  ((survivors c).map (fun p => (p.1, (p.1 * p.2) % M c))).eraseDups

def contractionTable : Radix → List (ℕ × ℕ)
  | .two =>
      [(2, 0), (2, 20), (2, 30), (2, 60), (2, 90), (2, 100),
       (3, 15), (3, 30), (3, 90), (3, 105), (4, 0), (4, 60),
       (5, 15), (5, 105), (6, 60), (8, 0)]
  | .three => [(2, 0), (2, 6), (4, 0)]
  | .threeHalves => [(2, 0)]
  | .fourThirds => [(2, 0)]

/-- The two Gaussian conjugate pairs at phase ±π/4 have different radii. -/
def Gaussian (c : Radix) (d j : ℕ) : Prop :=
  c = .two ∧ ((d = 2 ∧ (d * j % 120 = 30 ∨ d * j % 120 = 90)) ∨
    ((d = 3 ∨ d = 5) ∧ (d * j % 120 = 15 ∨ d * j % 120 = 105)))

instance instDecGaussian (c : Radix) (d j : ℕ) : Decidable (Gaussian c d j) := by
  unfold Gaussian
  infer_instance

private def imageTest (c : Radix) (p : ℕ × ℕ) : Bool :=
  let d := p.1
  let j := p.2
  decide (2 * (d * j) % M c = 0 ∨
    (c = .two ∧ d = 3 ∧ (d * j % 120 = 30 ∨ d * j % 120 = 90)) ∨
    Gaussian c d j ∨
    (c = .two ∧ d = 2 ∧ (d * j % 120 = 20 ∨ d * j % 120 = 100) ∧ orderSq c j = 6))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem contractions_checked (c : Radix) :
    images c = contractionTable c ∧ (survivors c).all (imageTest c) = true := by
  cases c <;> decide +kernel

theorem contraction_table (c : Radix) : images c = contractionTable c :=
  (contractions_checked c).1

/-- Exclude real images, the pair ±2√(-2), and the three Gaussian pairs.
The remaining pair has arguments ±π/3. -/
theorem contracted {c : Radix} {d j : ℕ} (h : FullCoset c d j) (hd : 1 < d)
    (hn : 2 * (d * j) % M c ≠ 0)
    (hi : ¬(c = .two ∧ d = 3 ∧ (d * j % 120 = 30 ∨ d * j % 120 = 90)))
    (hg : ¬Gaussian c d j) :
    c = .two ∧ d = 2 ∧ (d * j % 120 = 20 ∨ d * j % 120 = 100) ∧ orderSq c j = 6 := by
  have ht := List.all_eq_true.mp (contractions_checked c).2 (d, j) (survivor_mem h hd)
  unfold imageTest at ht
  rcases of_decide_eq_true ht with hr | hs | hgauss | hpair
  · exact (hn hr).elim
  · exact (hi hs).elim
  · exact (hg hgauss).elim
  · exact hpair

#print axioms possible_orders
#print axioms signed_order
#print axioms survivor_mem
#print axioms contraction_table
#print axioms contracted

end BBP.Plane

-- Cyclo120.lean
/-!
# Three quadratic characters on the common signed grid

No choice of a preferred complex primitive root is required. The elements
z^30, z^15 - z^45 and z^10 - z^50 have squares -1, 2 and 3 respectively.
Replacing any of these square roots by its negative leaves its character
unchanged.
-/

noncomputable section
namespace BBP.Plane
open Polynomial

theorem neg120 {z : ℂ} (hz : IsPrimitiveRoot z 120) : z^60 = -1 := by
  have hs : (z^60)^2 = (1 : ℂ)^2 := by
    rw [← pow_mul, one_pow]
    exact hz.pow_eq_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact False.elim ((by decide : ¬ (120 : ℕ) ∣ 60) ((hz.pow_eq_one_iff_dvd 60).mp h))
  · exact h

private theorem reduce60 {z : ℂ} (hz : IsPrimitiveRoot z 120) (n : ℕ) :
    z ^ n = z ^ (n % 60) * (-1) ^ (n / 60) := by
  calc
    z ^ n = z ^ (n % 60 + 60 * (n / 60)) :=
      congrArg (fun a : ℕ => z ^ a) (Nat.mod_add_div n 60).symm
    _ = _ := by rw [pow_add, pow_mul, neg120 hz]

private theorem sign_of_square (σ : ℂ ≃ₐ[ℚ] ℂ) {x y u : ℂ} (hs : x^2 = y^2)
    (he : σ y = u*y) : σ x = u*x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h, he]
  · rw [h, map_neg, he, mul_neg]

private theorem quadratic_squares {z : ℂ} (hz : IsPrimitiveRoot z 120) :
    Complex.I^2 = (z^30)^2 ∧
    (Real.sqrt 2 : ℂ)^2 = (z^15 - z^45)^2 ∧
    (Real.sqrt 3 : ℂ)^2 = (z^10 - z^50)^2 := by
  have h := neg120 hz
  have hs : z^40 - z^20 + 1 = 0 := by
    have hp : (z^40 - z^20 + 1) * (z^20 + 1) = 0 := by linear_combination h
    apply (mul_eq_zero.mp hp).resolve_right
    intro he
    have h40 : z^40 = 1 := by linear_combination (z^20 - 1) * he
    exact (by decide : ¬ (120 : ℕ) ∣ 40) ((hz.pow_eq_one_iff_dvd 40).mp h40)
  refine ⟨?_,?_,?_⟩
  · rw [Complex.I_sq, ← pow_mul]
    exact h.symm
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    linear_combination (2 - z^30) * h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    push_cast
    linear_combination (2 - z^40) * h + hs

private theorem primitive_conjugate {z : ℂ} (hz : IsPrimitiveRoot z 120) (t : ℕ)
    (ht : t.Coprime 120) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z ^ t := by
  have hi := cyclotomic.irreducible_rat (by decide : 0 < 120)
  have root {w : ℂ} (hw : IsPrimitiveRoot w 120) :
      aeval w (cyclotomic 120 ℚ) = 0 := by
    rw [hw.minpoly_eq_cyclotomic_of_irreducible (K := ℚ) hi]
    exact minpoly.aeval ℚ w
  exact BBP.Stage.roots_conjugate (cyclotomic.monic 120 ℚ) hi
    (root hz) (root (hz.pow_of_coprime t ht))

set_option maxHeartbeats 1200000 in
theorem action120 {z : ℂ} (hz : IsPrimitiveRoot z 120) (t : ℕ)
    (ht : t = 7 ∨ t = 19 ∨ t = 41 ∨ t = 119) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z ^ t ∧
      σ Complex.I = z ^ (if t = 41 then 0 else 60) * Complex.I ∧
      σ (Real.sqrt 2 : ℂ) = z ^ (if t = 19 then 60 else 0) * (Real.sqrt 2 : ℂ) ∧
      σ (Real.sqrt 3 : ℂ) = z ^ (if t = 119 then 0 else 60) * (Real.sqrt 3 : ℂ) := by
  have hc : t.Coprime 120 := by rcases ht with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨σ,hσ⟩ := primitive_conjugate hz t hc
  obtain ⟨hi,h₂,h₃⟩ := quadratic_squares hz
  refine ⟨σ,hσ,sign_of_square σ hi ?_,sign_of_square σ h₂ ?_,sign_of_square σ h₃ ?_⟩
  · rw [map_pow, hσ, ← pow_mul, reduce60 hz (t * 30)]
    rcases ht with rfl|rfl|rfl|rfl <;> norm_num [neg120 hz]
  · rw [map_sub, map_pow, map_pow, hσ, ← pow_mul, ← pow_mul,
      reduce60 hz (t * 15), reduce60 hz (t * 45)]
    rcases ht with rfl|rfl|rfl|rfl <;> norm_num [neg120 hz] <;> ring
  · rw [map_sub, map_pow, map_pow, hσ, ← pow_mul, ← pow_mul,
      reduce60 hz (t * 10), reduce60 hz (t * 50)]
    rcases ht with rfl|rfl|rfl|rfl <;> norm_num [neg120 hz] <;> ring

#print axioms neg120
#print axioms action120
end BBP.Plane
end

-- GridSign.lean
/-!
# Recovering the exact sign on the 120th-root grid

Every phase denominator in Section 13.3 divides 120. Squaring the signed
endpoint identity gives a divisibility condition. The original identity
then recovers the sign lost by squaring.
-/

namespace BBP.Plane

theorem grid_sign {c : Radix} {z : ℂ} {j b e : ℕ}
    (hz : IsPrimitiveRoot z 120)
    (hs : (z ^ ((120 / M c) * j)) ^ (2 * b) = (-1 : ℂ) ^ e) :
    ∃ f : ℕ, 4 * j * b = M c * f ∧ (-1 : ℚ) ^ e = (-1 : ℚ) ^ f := by
  let a := 120 / M c
  change (z ^ (a * j)) ^ (2 * b) = (-1 : ℂ) ^ e at hs
  have ha : 0 < a := by unfold a; cases c <;> decide
  have hm : a * M c = 120 := by unfold a; cases c <;> decide
  have hp : z ^ (a * (4 * j * b)) = 1 := by
    calc
      z ^ (a * (4 * j * b)) = ((z ^ (a * j)) ^ (2 * b)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = ((-1 : ℂ) ^ e) ^ 2 := by rw [hs]
      _ = 1 := by rw [← pow_mul, Nat.mul_comm e 2, pow_mul]; norm_num
  obtain ⟨f,hf⟩ := (hz.pow_eq_one_iff_dvd _).mp hp
  have hb : 4 * j * b = M c * f := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← Nat.mul_assoc a (M c), hm]
    exact hf
  have he : a * j * (2 * b) = 60 * f := by
    have h : 2 * (a * j * (2 * b)) = 120 * f := by
      calc
        _ = a * (4 * j * b) := by ring
        _ = 120 * f := hf
    omega
  have hes : (-1 : ℂ) ^ e = (-1 : ℂ) ^ f := by
    rw [← hs, ← pow_mul, he, pow_mul, neg120 hz]
  have heq : (((-1 : ℚ) ^ e : ℚ) : ℂ) = (((-1 : ℚ) ^ f : ℚ) : ℂ) := by
    push_cast
    exact hes
  exact ⟨f, hb, by exact_mod_cast heq⟩

theorem signed_order_of_grid {c : Radix} {z : ℂ} {d j b e : ℕ}
    (hz : IsPrimitiveRoot z 120) (h : FullCoset c d j) (hord : 1 < orderSq c j)
    (hs : (z ^ ((120 / M c) * j)) ^ (2 * b) = (-1 : ℂ) ^ e) :
    ∃ k : ℕ, b = (orderSq c j / 2) * k ∧ (-1 : ℚ) ^ e = (-1 : ℚ) ^ k := by
  obtain ⟨f, hf, he⟩ := grid_sign hz hs
  obtain ⟨k, hk, hk'⟩ := signed_order h hord hf
  exact ⟨k, hk, he.trans hk'⟩

#print axioms grid_sign
#print axioms signed_order_of_grid

end BBP.Plane

-- SixTypes.lean
/-!
# Signed types and the primitive quotient in degree one

The order calculation uses the signed rational bases, including the parity of
the exponent.  The subsequent linear algebra applies to any family of spaces
whose generators at a grid have been identified.  In particular it does not
presume that a comparison of the six rows proves analytic exhaustiveness.
-/

noncomputable section
namespace BBP.Plane

open BBP.Transform

inductive Row where
  | L1 | L2 | L3 | L4 | L5 | L6
  deriving DecidableEq

def Row.N : Row → ℕ
  | .L1 => 2
  | .L2 => 3
  | .L3 => 4
  | .L4 => 6
  | .L5 => 12
  | .L6 => 12

def Row.B : Row → ℚ
  | .L1 => -3
  | .L2 => -8
  | .L3 => -4
  | .L4 => -64 / 27
  | .L5 => -64
  | .L6 => -729 / 64

def Row.value : Row → ℝ
  | .L1 => Real.sqrt 3
  | .L2 => Real.sqrt 3
  | .L3 => 1
  | .L4 => Real.sqrt 3
  | .L5 => Real.sqrt 3
  | .L6 => 1

theorem Row.N_pos (i : Row) : 0 < i.N := by cases i <;> decide

theorem Row.base_gt (i : Row) : 1 < |i.B| := by cases i <;> norm_num [Row.B]

theorem Row.value_ne_zero (i : Row) : i.value ≠ 0 := by
  cases i <;> norm_num [Row.value]

theorem lifts_refl (N : ℕ) (B : ℚ) : Lifts N B N B :=
  ⟨1, 1, by decide, by decide, by simp, by simp⟩

theorem lifts_length_le {L N : ℕ} {D B : ℚ} (h : Lifts L D N B) : L ≤ N := by
  obtain ⟨k, m, hk, hm, _, e⟩ := h
  rw [e]
  simpa only [one_mul] using
    Nat.mul_le_mul_right L (show 1 ≤ k*m from Nat.mul_pos hk hm)

private theorem first_factor {k m : ℕ} (hm : 0 < m) : k ≤ k*m := by
  simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ m from hm)

theorem lifts_same_length {L N : ℕ} {D B : ℚ} (hL : 0 < L)
    (h : Lifts L D N B) (e : N = L) : B = D := by
  obtain ⟨k, m, hk, hm, eb, en⟩ := h
  have prod : k*m = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hL
    rw [Nat.mul_comm L (k*m), ← en, e, Nat.mul_one]
  have bound : k ≤ k*m := first_factor hm
  rw [eb, show k = 1 by omega, pow_one]

-- A lift between the listed rows has exponent at most 12/2 = 6.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem signed_powers (i j : Row) :
    ∀ k : Fin 6, j.B = i.B ^ (k.val + 1) →
      i = j ∨ (i = .L3 ∧ j = .L5) := by
  cases i <;> cases j <;> decide +kernel

theorem row_lifts_iff (i j : Row) :
    Lifts i.N i.B j.N j.B ↔ i = j ∨ (i = .L3 ∧ j = .L5) := by
  constructor
  · rintro ⟨k, m, hk, hm, eb, en⟩
    have lo : 2 ≤ i.N := by cases i <;> decide
    have hi : j.N ≤ 12 := by cases j <;> decide
    have bound := Nat.mul_le_mul_left (k*m) lo
    have km : k ≤ k*m := first_factor hm
    have h : k - 1 < 6 := by omega
    have p := signed_powers i j ⟨k-1, h⟩
    change j.B = i.B ^ (k - 1 + 1) → _ at p
    rw [Nat.sub_add_cancel hk] at p
    exact p eb
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact lifts_refl _ _
    · exact ⟨3, 1, by decide, by decide, by norm_num [Row.B], by decide⟩

theorem proper_row_lift_iff (i j : Row) :
    Lifts i.N i.B j.N j.B ∧ i.N < j.N ↔ i = .L3 ∧ j = .L5 := by
  rw [row_lifts_iff]
  constructor
  · rintro ⟨rfl | h, lt⟩
    · exact False.elim (lt_irrefl _ lt)
    · exact h
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩

/-- The directions furnished by the six rows after all allowed lifts. -/
def supplied (N : ℕ) (B : ℚ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ i : Row, Lifts i.N i.B N B ∧ x = i.value}

theorem mem_supplied {N : ℕ} {B : ℚ} (i : Row) (h : Lifts i.N i.B N B) :
    i.value ∈ supplied N B :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem supplied_mono {L N : ℕ} {D B : ℚ} (h : Lifts L D N B) :
    supplied L D ≤ supplied N B := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, hi, rfl⟩
  exact mem_supplied i (hi.trans h)

/-- The sum of all the earlier spaces, including arbitrary linear
combinations of values from distinct proper predecessors. -/
def old (W : ℕ → ℚ → Submodule ℚ ℝ) (N : ℕ) (B : ℚ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ (L : ℕ) (D : ℚ),
    0 < L ∧ 1 < |D| ∧ Lifts L D N B ∧ L < N ∧ x ∈ W L D}

def Primitive (W : ℕ → ℚ → Submodule ℚ ℝ) (N : ℕ) (B : ℚ) : Prop :=
  W N B ≠ old W N B

theorem old_le_of_lifts (W : ℕ → ℚ → Submodule ℚ ℝ)
    (mono : ∀ L D N B, 0 < L → 1 < |D| → Lifts L D N B → W L D ≤ W N B)
    (N : ℕ) (B : ℚ) : old W N B ≤ W N B := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨L, D, hl, hd, h, _, hx⟩
  exact mono L D N B hl hd h hx

/-- At L5 the rational line is inherited from L3. -/
def inherited (i : Row) : Submodule ℚ ℝ :=
  if i = .L5 then Submodule.span ℚ ({1} : Set ℝ) else ⊥

theorem value_not_inherited (i : Row) : i.value ∉ inherited i := by
  by_cases hi : i = .L5
  · subst i
    rw [inherited, ite_eq_left rfl, Row.value]
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def, mul_one] at hq
    have irr : Irrational (Real.sqrt 3) := by
      simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
    exact irr ⟨q, hq⟩
  · rw [inherited, ite_eq_right hi, Submodule.mem_bot]
    exact i.value_ne_zero

theorem old_at_row (W : ℕ → ℚ → Submodule ℚ ℝ)
    (cover : ∀ N B, 0 < N → 1 < |B| → W N B = supplied N B)
    (i : Row) : old W i.N i.B = inherited i := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨L, D, hl, hd, lift, lt, hx⟩
    rw [cover L D hl hd] at hx
    have sub : supplied L D ≤ inherited i := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨j, hj, rfl⟩
      obtain ⟨rfl, rfl⟩ := (proper_row_lift_iff j i).mp
        ⟨hj.trans lift, lt_of_le_of_lt (lifts_length_le hj) lt⟩
      rw [inherited, ite_eq_left rfl, Row.value]
      exact Submodule.subset_span (Set.mem_singleton (1 : ℝ))
    exact sub hx
  · by_cases hi : i = .L5
    · subst i
      rw [inherited, ite_eq_left rfl]
      refine Submodule.span_le.mpr ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      have lift := (proper_row_lift_iff .L3 .L5).mpr ⟨rfl, rfl⟩
      refine Submodule.subset_span ⟨Row.L3.N, Row.L3.B, Row.L3.N_pos,
        Row.L3.base_gt, lift.1, lift.2, ?_⟩
      rw [cover _ _ Row.L3.N_pos Row.L3.base_gt]
      exact mem_supplied .L3 (lifts_refl _ _)
    · rw [inherited, ite_eq_right hi]
      exact bot_le

theorem primitive_iff (W : ℕ → ℚ → Submodule ℚ ℝ)
    (cover : ∀ N B, 0 < N → 1 < |B| → W N B = supplied N B)
    {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) :
    Primitive W N B ↔ ∃ i : Row, N = i.N ∧ B = i.B := by
  constructor
  · intro hp
    by_contra missing
    apply hp
    rw [cover N B hn hb]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨i, hi, rfl⟩
      have lt : i.N < N := by
        rcases (lifts_length_le hi).lt_or_eq with h | h
        · exact h
        · exact False.elim (missing ⟨i, h.symm, lifts_same_length i.N_pos hi h.symm⟩)
      refine Submodule.subset_span ⟨i.N, i.B, i.N_pos, i.base_gt, hi, lt, ?_⟩
      rw [cover _ _ i.N_pos i.base_gt]
      exact mem_supplied i (lifts_refl _ _)
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨L, D, hl, hd, h, _, hx⟩
      rw [cover L D hl hd] at hx
      exact supplied_mono h hx
  · rintro ⟨i, rfl, rfl⟩
    unfold Primitive
    rw [old_at_row W cover i, cover _ _ i.N_pos i.base_gt]
    intro e
    apply value_not_inherited i
    rw [← e]
    exact mem_supplied i (lifts_refl _ _)

theorem supplied_primitive_iff {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) :
    Primitive supplied N B ↔ ∃ i : Row, N = i.N ∧ B = i.B :=
  primitive_iff supplied (fun _ _ _ _ => rfl) hn hb

#print axioms row_lifts_iff
#print axioms proper_row_lift_iff
#print axioms supplied_mono
#print axioms old_le_of_lifts
#print axioms value_not_inherited
#print axioms old_at_row
#print axioms primitive_iff
#print axioms supplied_primitive_iff

end BBP.Plane
end

-- Routes.lean
namespace BBP.Plane
open BBP.Transform

inductive Axis where | unit | surd
  deriving DecidableEq

def radix : Radix → ℚ
  | .two => 2
  | .three => 3
  | .threeHalves => 3/2
  | .fourThirds => 4/3

noncomputable def Axis.value : Axis → ℝ
  | .unit => 1
  | .surd => Real.sqrt 3

def firstTest : Axis → ℕ
  | .unit => 7
  | .surd => 41

def secondTest (c : Radix) : Axis → ℕ
  | .unit => if c = .two then 19 else 119
  | .surd => 119

def shiftTwo (t : ℕ) := if t = 19 then 60 else 0
def shiftThree (t : ℕ) := if t = 119 then 0 else 60

def shift (c : Radix) (t : ℕ) : ℕ :=
  match c with
  | .two => shiftTwo t
  | .three => shiftThree t
  | .threeHalves => shiftThree t + shiftTwo t
  | .fourThirds => shiftThree t

def fixedPhase (c : Radix) (d j t : ℕ) : Bool :=
  let r := (120 / M c) * j * d
  (shift c t * d + t * r) % 120 == r % 120

/-- (d, order, source, exponent factor, dilation factor). -/
abbrev Route := ℕ × ℕ × Row × ℕ × ℕ

def routes : Radix → Axis → List Route
  | .two, .unit => [(1,4,.L3,1,1), (1,12,.L3,3,1), (1,20,.L3,5,1)]
  | .two, .surd => [(1,6,.L2,1,2), (1,12,.L5,1,1), (2,6,.L2,1,1)]
  | .three, .surd => [(1,2,.L1,1,1), (1,6,.L1,3,1)]
  | .threeHalves, .unit => [(1,12,.L6,1,1)]
  | .fourThirds, .surd => [(1,6,.L4,1,1)]
  | _, _ => []

def axisOf : Row → Axis
  | .L3 | .L6 => .unit
  | _ => .surd

def routeTest (c : Radix) (a : Axis) (dj : ℕ × ℕ) : Bool :=
  let (d,j) := dj
  fixedPhase c d j (firstTest a) || fixedPhase c d j (secondTest c a) ||
  decide (Gaussian c d j) ||
  (routes c a).any (fun p => p.1 == d && p.2.1 == orderSq c j)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem all_routes (c : Radix) (a : Axis) (ha : c = .threeHalves → a = .unit) :
    (((phases c).map (fun j => (1,j))) ++ survivors c).all (routeTest c a) = true := by
  cases c <;> cases a <;> first | decide +kernel | exact (by cases ha rfl)

theorem find_route {c : Radix} {a : Axis} {d j : ℕ}
    (ha : c = .threeHalves → a = .unit)
    (h : FullCoset c d j) (hg : ¬ Gaussian c d j)
    (h₁ : fixedPhase c d j (firstTest a) ≠ true)
    (h₂ : fixedPhase c d j (secondTest c a) ≠ true) :
    ∃ i u m, (d,orderSq c j,i,u,m) ∈ routes c a := by
  have hj : (d,j) ∈ ((phases c).map (fun r => (1,r))) ++ survivors c := by
    apply List.mem_append.mpr
    rcases (show 1 ≤ d from h.1).eq_or_lt with hd | hd
    · exact Or.inl (List.mem_map.mpr ⟨j, phase_mem h, by rw [hd]⟩)
    · exact Or.inr (survivor_mem h hd)
  have ht := List.all_eq_true.mp (all_routes c a ha) (d,j) hj
  have hit : (routes c a).any (fun p => p.1 == d && p.2.1 == orderSq c j) = true := by
    unfold routeTest at ht
    rcases Bool.or_eq_true_iff.mp ht with hh | hh
    · rcases Bool.or_eq_true_iff.mp hh with hh | hh
      · exact False.elim ((Bool.or_eq_true_iff.mp hh).elim h₁ h₂)
      · exact False.elim (hg (of_decide_eq_true hh))
    · exact hh
  obtain ⟨⟨r,n,i,u,m⟩,hp,he⟩ := List.any_eq_true.mp hit
  have eq1 : r = d := eq_of_beq (Bool.and_eq_true_iff.mp he).1
  have eq2 : n = orderSq c j := eq_of_beq (Bool.and_eq_true_iff.mp he).2
  subst r n
  exact ⟨i,u,m,hp⟩

theorem route_data {c : Radix} {a : Axis} {d n : ℕ} {i : Row} {u m : ℕ}
    (h : (d,n,i,u,m) ∈ routes c a) :
    1 < n ∧ 0 < u ∧ 0 < m ∧ axisOf i = a ∧
    i.B ^ u = (-1 : ℚ) * radix c ^ (n/2) ∧ d * (u * m * i.N) = 2 * (n/2) := by
  let test : Route → Bool := fun ⟨r,s,l,v,w⟩ =>
    decide (1 < s ∧ 0 < v ∧ 0 < w ∧ axisOf l = a ∧
    l.B ^ v = (-1 : ℚ) * radix c ^ (s/2) ∧ r * (v * w * l.N) = 2 * (s/2))
  have ht : (routes c a).all test = true := by
    unfold test
    cases c <;> cases a <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ht _ h)

theorem routed_lift {c : Radix} {a : Axis} {d j b e l N : ℕ} {B : ℚ} {z : ℂ}
    (hb : 0 < b) (hl : 0 < l) (hlen : d * N = 2 * b * l)
    (hp : FullCoset c d j) (hz : IsPrimitiveRoot z 120)
    (he : (z ^ ((120 / M c) * j)) ^ (2 * b) = (-1 : ℂ)^e)
    (hB : B = (-1 : ℚ)^e * radix c ^ b)
    (hr : ∃ i u m, (d,orderSq c j,i,u,m) ∈ routes c a) :
    a.value ∈ supplied N B := by
  obtain ⟨i,u,m,hi⟩ := hr
  obtain ⟨hn,hu,hm,hv,hbase,hdegree⟩ := route_data hi
  obtain ⟨k,hk,hs⟩ := signed_order_of_grid hz hp hn he
  have hkp : 0 < k := Nat.pos_of_ne_zero (by intro H; rw [H,mul_zero] at hk; omega)
  have hva : i.value = a.value := by
    rw [← hv]
    cases i <;> rfl
  rw [← hva]
  refine mem_supplied i ⟨u*k,m*l, Nat.mul_pos hu hkp, Nat.mul_pos hm hl, ?_, ?_⟩
  · rw [hB, hs, hk, pow_mul i.B, hbase, mul_pow, pow_mul]
  · apply Nat.eq_of_mul_eq_mul_left hp.1
    rw [hlen, hk]
    calc
      _ = 2 * (orderSq c j / 2) * (k * l) := by ring
      _ = _ := by rw [← hdegree]; ring

#print axioms all_routes
#print axioms find_route
#print axioms route_data
#print axioms routed_lift
end BBP.Plane

-- GaussianFive.lean
/-!
# The two places above five in the contracted dyadic rows

In each relevant row the image residue is r = dj mod 120. A point has
coordinates x + y√(-s), with s = 1 for a Gaussian entry. The two reductions
i ↦ 2 and i ↦ 3 are tested independently. The balance equations of the
logarithmic argument remain explicit hypotheses in `FiveBalance`.
-/

namespace BBP.Plane

namespace Five

structure Point where
  x : ℤ
  y : ℤ
  s : ℤ

def coord : ℕ → ℕ → Point
  | 2,   0 => ⟨ 2,  0, 0⟩
  | 2,  20 => ⟨ 1,  1, 3⟩
  | 2,  30 => ⟨ 0,  2, 1⟩
  | 2,  60 => ⟨-2,  0, 0⟩
  | 2,  90 => ⟨ 0, -2, 1⟩
  | 2, 100 => ⟨ 1, -1, 3⟩
  | 3,  15 => ⟨ 2,  2, 1⟩
  | 3,  30 => ⟨ 0,  2, 2⟩
  | 3,  90 => ⟨ 0, -2, 2⟩
  | 3, 105 => ⟨ 2, -2, 1⟩
  | 5,  15 => ⟨ 4,  4, 1⟩
  | 5, 105 => ⟨ 4, -4, 1⟩
  | _,   _ => ⟨ 0,  0, 0⟩

def row (d : ℕ) : List ℕ :=
  ((contractionTable .two).filter (fun p => p.1 == d)).map Prod.snd

def Point.normSq (p : Point) : ℤ := p.x ^ 2 + p.s * p.y ^ 2

def Point.gap (p : Point) : ℤ := (1 - p.x) ^ 2 + p.s * p.y ^ 2

def Point.residue (p : Point) (t : ℤ) : ℤ := (1 - p.x - p.y * t) % 5

def detect (d : ℕ) (t : ℤ) (r : ℕ) : Bool :=
  decide ((coord d r).s = 1 ∧ (coord d r).residue t = 0)

private def normTest (d r : ℕ) : Bool :=
  let p := coord d r
  decide (p.normSq = 2 ^ d ∧ p.normSq % 5 ≠ 0 ∧
    (p.s = 1 → p.gap = if d = 5 then 25 else 5) ∧
    (p.s ≠ 1 → p.gap % 5 ≠ 0))

/-- The denominators are units. The only numerators divisible by five in
norm are the listed Gaussian pairs, of norms 5, 5 and 25 respectively. -/
theorem norms {d r : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5) (hr : r ∈ row d) :
    (coord d r).normSq = 2 ^ d ∧ (coord d r).normSq % 5 ≠ 0 ∧
    ((coord d r).s = 1 → (coord d r).gap = if d = 5 then 25 else 5) ∧
    ((coord d r).s ≠ 1 → (coord d r).gap % 5 ≠ 0) := by
  have h : (row d).all (normTest d) = true := by
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have ht := List.all_eq_true.mp h r hr
  unfold normTest at ht
  exact of_decide_eq_true ht

theorem single_hit {d j : ℕ} (hg : Gaussian .two d j) :
    ∃ t : ℤ, (t ^ 2 + 1) % 5 = 0 ∧
      (row d).filter (detect d t) = [d * j % 120] := by
  rcases hg.2 with ⟨rfl, h | h⟩ | ⟨hd, h⟩
  · refine ⟨3, by decide, ?_⟩
    rw [h]
    decide +kernel
  · refine ⟨2, by decide, ?_⟩
    rw [h]
    decide +kernel
  · rcases hd with rfl | rfl <;> rcases h with h | h
    · refine ⟨2, by decide, ?_⟩
      rw [h]
      decide +kernel
    · refine ⟨3, by decide, ?_⟩
      rw [h]
      decide +kernel
    · refine ⟨3, by decide, ?_⟩
      rw [h]
      decide +kernel
    · refine ⟨2, by decide, ?_⟩
      rw [h]
      decide +kernel

end Five

/-- Local input at each place above five. The weight at an absent
endpoint is extended by zero. For non-Gaussian entries only the necessary
condition on the norm is used, with no splitting assumption. -/
def FiveBalance (d : ℕ) (w : ℕ → ℂ) : Prop :=
  (d = 2 ∨ d = 3 ∨ d = 5) →
  ∀ t : ℤ, (t ^ 2 + 1) % 5 = 0 →
    ∃ v : ℕ → ℤ,
      (∀ r ∈ Five.row d, v r ≠ 0 → (Five.coord d r).gap % 5 = 0) ∧
      (∀ r ∈ Five.row d, (Five.coord d r).s = 1 →
        (v r ≠ 0 ↔ (Five.coord d r).residue t = 0)) ∧
      (∑ r ∈ (Five.row d).toFinset, (v r : ℂ) * w r) = 0

theorem gaussian_exclusion {c : Radix} {d j : ℕ} {w : ℕ → ℂ}
    (hb : c = .two → FiveBalance d w) (hw : w (d * j % M c) ≠ 0) :
    ¬Gaussian c d j := by
  intro hg
  have hc := hg.1
  subst c
  have hd : d = 2 ∨ d = 3 ∨ d = 5 := by
    rcases hg.2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨t, ht, hu⟩ := Five.single_hit hg
  obtain ⟨v, hv, hres, hsum⟩ := hb rfl hd t ht
  have hit (r : ℕ) (hr : r ∈ Five.row d) :
      v r ≠ 0 ↔ Five.detect d t r = true := by
    unfold Five.detect
    constructor
    · intro hn
      have hs : (Five.coord d r).s = 1 := by
        by_contra hne
        exact (Five.norms hd hr).2.2.2 hne (hv r hr hn)
      exact decide_eq_true ⟨hs, (hres r hr hs).mp hn⟩
    · intro hy
      obtain ⟨hs, hx⟩ := of_decide_eq_true hy
      exact (hres r hr hs).mpr hx
  let r := d * j % 120
  have hmem : r ∈ (Five.row d).filter (Five.detect d t) := by
    rw [hu]
    exact List.mem_singleton.mpr rfl
  obtain ⟨hr, hf⟩ := List.mem_filter.mp hmem
  have hvne : (v r : ℂ) ≠ 0 := by exact_mod_cast (hit r hr).mpr hf
  have hone : (∑ a ∈ (Five.row d).toFinset, (v a : ℂ) * w a) = (v r : ℂ) * w r := by
    refine Finset.sum_eq_single_of_mem r (List.mem_toFinset.mpr hr) ?_
    intro a ha hne
    have hrow : a ∈ Five.row d := List.mem_toFinset.mp ha
    have hvz : v a = 0 := by
      by_contra hn
      have hm := List.mem_filter.mpr ⟨hrow, (hit a hrow).mp hn⟩
      rw [hu] at hm
      exact hne (List.mem_singleton.mp hm)
    rw [hvz, Int.cast_zero, zero_mul]
  exact (mul_ne_zero hvne (show w r ≠ 0 from hw)) (hone.symm.trans hsum)

#print axioms Five.norms
#print axioms Five.single_hit
#print axioms gaussian_exclusion

end BBP.Plane

-- WeightSpan.lean
/-!
# The rational span of the active weights

Apply Baker transport to rational coordinates of the quotient by the
span of the weights, as in the degree-two linear algebra of BBPCoordinates.
The logarithms need not be independent, and their branches are unchanged.
-/

noncomputable section
namespace BBP.Plane

open BBP.Coordinates

private def includeWeight (K : Subfield ℂ) : K →ₗ[ℚ] ℂ where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' := by
    intro q x
    simp [Algebra.smul_def]

theorem weight_span {K : Subfield ℂ} {ι : Type} [Fintype ι]
    (baker : BakerIndependence) (alg : ∀ x : K, IsAlgebraic ℚ (x : ℂ))
    (δ : ι → ℂ) (hn : ∀ i, δ i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (δ i))
    (a : ι → K) (u : K)
    (h : (∑ i, (a i : ℂ) * Complex.log (δ i)) = (u : ℂ) * (Real.pi * Complex.I)) :
    (u : ℂ) ∈ Submodule.span ℚ (Set.range fun i => (a i : ℂ)) := by
  classical
  let S := Submodule.span ℚ (Set.range fun i => (a i : ℂ))
  let b := Module.Basis.ofVectorSpace ℚ (ℂ ⧸ S)
  have hP : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hu : S.mkQ (u : ℂ) = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    let f : K →ₗ[ℚ] ℚ := (b.coord j).comp (S.mkQ.comp (includeWeight K))
    have hf (i : ι) : f (a i) = 0 := by
      have hw : (a i : ℂ) ∈ S := Submodule.subset_span ⟨i,rfl⟩
      have hi : S.mkQ (a i : ℂ) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hw
      change b.coord j (S.mkQ (a i : ℂ)) = 0
      rw [hi, map_zero]
    have he : (∑ i, (f (a i) : ℂ) * Complex.log (δ i)) =
        (f u : ℂ) * (Real.pi * Complex.I) :=
      transport_pi baker alg δ hn ha a u ((Algebra.linearMap ℚ ℂ).comp f) h
    simp only [hf, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at he
    have hc : (f u : ℂ) = 0 := (mul_eq_zero.mp he.symm).resolve_right hP
    change f u = 0
    exact_mod_cast hc
  exact (Submodule.Quotient.mk_eq_zero S).mp hu

#print axioms weight_span
end BBP.Plane
end

-- BBPL5.lean
noncomputable section
namespace BBP.Dimension

open Real

open scoped ComplexConjugate

private def z5 (t : ℝ) : ℂ := ⟨(1+t)/4,(t-1)/4⟩

private def T5 (t : ℝ) : Fin 13 → ℂ := ![
  1, z5 t, ⟨t/4,1/4⟩, ⟨1/4,1/4⟩, ⟨1/8,t/8⟩,
  ⟨(t-1)/16,(1+t)/16⟩, ⟨0,1/8⟩, ⟨(1-t)/32,(1+t)/32⟩,
  ⟨-1/32,t/32⟩, ⟨-1/32,1/32⟩, ⟨-t/64,1/64⟩,
  ⟨(-1-t)/128,(t-1)/128⟩, ⟨-1/64,0⟩]

set_option maxHeartbeats 1000000 in
private lemma powers5 (t : ℝ) (ht : t ^ 2 = 3) :
    ∀ i : Fin 13, (z5 t) ^ i.val = T5 t i := by
  apply powers (N := 12) (z5 t) (T5 t) (by rfl)
  intro i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [T5,z5,Complex.mul_re,Complex.mul_im] <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- L5 gives the same multiplier as L2 at a different signed type. -/
theorem L5 :
    HasSum (term (-64) 12 ![9/2,0,0,9/4,9/8,0,9/16,9/16,0,0,9/64,0])
      (Real.sqrt 3 * π) := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (-r) ^ 2 = 3 := by nlinarith
  have hp : 0 < r := by unfold r; positivity
  let w := conj (z5 (-r))
  have ht (i : Fin 13) : w ^ i.val = conj (T5 (-r) i) := by
    unfold w
    rw [← map_pow, powers5 (-r) hn i]
  refine groupPair (by decide) _ (z5 r) w (3*r) r ?_ ?_ ?_ ?_ ?_ ?_
  · apply inside
    norm_num [z5]
    nlinarith
  · apply inside
    norm_num [w,z5]
    nlinarith
  · rw [show (z5 r)^12 = T5 r 12 from powers5 r hr 12]
    apply Complex.ext <;> norm_num [T5]
  · rw [show w^12 = conj (T5 (-r) 12) from ht 12]
    apply Complex.ext <;> norm_num [T5]
  · have hu : 0 < (1-z5 r).re := by
      norm_num [z5]
      nlinarith [sq_nonneg (r-3)]
    have hv : 0 < (1-w).re := by
      norm_num [w,z5]
      linarith
    have he : (1-z5 r)*(1-w) = 1-z4 r := by
      apply Complex.ext <;> norm_num [w,z5,z4,Complex.mul_re,Complex.mul_im] <;> nlinarith
    have hf := (phases24 r hr hp).2
    rw [← he,addArg hu hv] at hf
    rw [show -(1-z5 r).arg + -(1-w).arg = π/3 by linarith]
    ring
  · intro i
    rw [show (z5 r)^(i.val+1) = T5 r i.succ from powers5 r hr i.succ,
      show w^(i.val+1) = conj (T5 (-r) i.succ) from ht i.succ]
    fin_cases i <;> norm_num [T5,z5] <;> nlinarith

#print axioms L5

end BBP.Dimension
end

-- SixEval.lean
/-! Exact fixed-type versions of the six evaluations in §13.2.
The earlier witnesses in BBPBridge concern the whole radix.
Here the displayed length, sign and rational vector are part of the statement.
Entries include the factor h of the table. -/
noncomputable section
namespace BBP.Dimension
open Real

theorem L1_sum : HasSum (term (-3) 2 ![6, 0]) (Real.sqrt 3 * π) := by
  refine BBP.Analytic.madhava.congr_fun ?_
  intro n
  unfold term
  rw [show (((-3 : ℚ) : ℝ))⁻¹ = (-1/3 : ℝ) by norm_num]
  norm_num [Fin.sum_univ_succ]
  ring

theorem L2_sum : HasSum (term (-8) 3 ![9/2,9/4,0]) (Real.sqrt 3 * π) := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := by unfold r; positivity
  have hz : ‖z2 r‖ < 1 := by
    apply inside
    simp only [z2]
    nlinarith
  let T : Fin 4 → ℂ := ![1, z2 r, ⟨-1/8,r/8⟩, ⟨-1/8,0⟩]
  have ht : ∀ i : Fin 4, (z2 r) ^ i.val = T i := by
    apply powers (N := 3) (z2 r) T (by rfl)
    intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [T,z2,Complex.mul_re,Complex.mul_im] <;> nlinarith
  have p : (z2 r)^3 = ((((-8 : ℚ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [show (z2 r)^3 = T 3 from ht 3]
    apply Complex.ext <;> norm_num [T]
  refine groupPair (by decide) _ (z2 r) (z2 r) (3*r) r hz hz p p ?_ ?_
  · rw [(phases24 r hr hp).1]
    ring
  · intro i
    rw [show (z2 r)^(i.val+1) = T i.succ from ht i.succ]
    fin_cases i <;> norm_num [T,z2] <;> nlinarith

theorem L3_sum : HasSum (term (-4) 4 ![2,2,1,0]) ((1 : ℝ) * π) := by
  rw [one_mul]
  refine BBP.Euler.euler.congr_fun ?_
  intro n
  unfold term
  rw [show (((-4 : ℚ) : ℝ))⁻¹ = (-1/4 : ℝ) by norm_num]
  norm_num [Fin.sum_univ_succ]
  ring

theorem L4_sum : HasSum (term (-64/27) 6 ![9/4,27/8,27/8,81/32,81/64,0]) (Real.sqrt 3 * π) := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := by unfold r; positivity
  have hz : ‖z4 r‖ < 1 := by
    apply inside
    simp only [z4]
    nlinarith
  let T : Fin 7 → ℂ := ![1, z4 r, ⟨3/8,3*r/8⟩, ⟨0,3*r/8⟩,
    ⟨-9/32,9*r/32⟩, ⟨-27/64,9*r/64⟩, ⟨-27/64,0⟩]
  have ht : ∀ i : Fin 7, (z4 r) ^ i.val = T i := by
    apply powers (N := 6) (z4 r) T (by rfl)
    intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [T,z4,Complex.mul_re,Complex.mul_im] <;> nlinarith
  have p : (z4 r)^6 = ((((-64/27 : ℚ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [show (z4 r)^6 = T 6 from ht 6]
    apply Complex.ext <;> norm_num [T]
  refine groupPair (by decide) _ (z4 r) (z4 r) (3*r/2) r hz hz p p ?_ ?_
  · rw [(phases24 r hr hp).2]
    ring
  · intro i
    rw [show (z4 r)^(i.val+1) = T i.succ from ht i.succ]
    fin_cases i <;> norm_num [T,z4] <;> nlinarith

theorem L5_sum :
    HasSum (term (-64) 12 ![9/2,0,0,9/4,9/8,0,9/16,9/16,0,0,9/64,0])
      (Real.sqrt 3 * π) := L5

private def fixedz6 (t : ℝ) : ℂ := ⟨(3+t)/6,(3-t)/6⟩

private def fixedT6 (t : ℝ) : Fin 13 → ℂ := ![
  1, fixedz6 t, ⟨t/3,1/3⟩, ⟨2*t/9,2*t/9⟩, ⟨2/9,2*t/9⟩,
  ⟨2/9-2*t/27,2/9+2*t/27⟩, ⟨0,8/27⟩, ⟨-4/27+4*t/81,4/27+4*t/81⟩,
  ⟨-8/81,8*t/81⟩, ⟨-16*t/243,16*t/243⟩, ⟨-16*t/243,16/243⟩,
  ⟨-16/243-16*t/729,16/243-16*t/729⟩, ⟨-64/729,0⟩]

set_option maxHeartbeats 1000000 in
private lemma fixedpowers6 (t : ℝ) (ht : t ^ 2 = 3) :
    ∀ i : Fin 13, (fixedz6 t) ^ i.val = fixedT6 t i := by
  apply powers (N := 12) (fixedz6 t) (fixedT6 t) (by rfl)
  intro i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [fixedT6,fixedz6,Complex.mul_re,Complex.mul_im] <;> nlinarith

private lemma fixeddata6 (t : ℝ) (ht : t ^ 2 = 3) :
    ‖fixedz6 t‖ < 1 ∧ (fixedz6 t)^12 = ((((-729/64 : ℚ) : ℝ)⁻¹ : ℝ) : ℂ) ∧
    -(1-fixedz6 t).arg = π/4 := by
  refine ⟨?_, ?_, ?_⟩
  · apply inside
    simp only [fixedz6]
    nlinarith
  · rw [show (fixedz6 t)^12 = fixedT6 t 12 from fixedpowers6 t ht 12]
    apply Complex.ext <;> norm_num [fixedT6]
  · have hp : 0 < (1-fixedz6 t).re := by
      norm_num [fixedz6]
      nlinarith [sq_nonneg (t - 3)]
    have h : ((1-fixedz6 t)*(1-fixedz6 t)).arg = -(π/2) := by
      apply Complex.arg_eq_neg_pi_div_two_iff.mpr
      constructor <;> norm_num [fixedz6,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [sq_nonneg (t - 2)]
    rw [addArg hp hp] at h
    linarith

set_option maxHeartbeats 1000000 in
theorem L6_sum :
    HasSum (term (-729/64) 12 ![2,4/3,0,0,8/9,32/27,16/27,0,0,64/243,64/243,0])
      ((1 : ℝ) * π) := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (-r) ^ 2 = 3 := by nlinarith
  obtain ⟨hz,pz,az⟩ := fixeddata6 r hr
  obtain ⟨hw,pw,aw⟩ := fixeddata6 (-r) hn
  refine groupPair (by decide) _ (fixedz6 r) (fixedz6 (-r)) 2 1 hz hw pz pw ?_ ?_
  · rw [az,aw]
    ring
  · intro i
    rw [show (fixedz6 r)^(i.val+1) = fixedT6 r i.succ from fixedpowers6 r hr i.succ,
        show (fixedz6 (-r))^(i.val+1) = fixedT6 (-r) i.succ from fixedpowers6 (-r) hn i.succ]
    fin_cases i <;> norm_num [fixedT6,fixedz6] <;> ring

#print axioms L1_sum
#print axioms L2_sum
#print axioms L3_sum
#print axioms L4_sum
#print axioms L5_sum
#print axioms L6_sum

end BBP.Dimension

namespace BBP.Plane

/-- The coefficient at Lean index i is h times the entry at offset i+1. -/
def coeff : (i : Row) → Fin i.N → ℚ
  | .L1 => ![6,0]
  | .L2 => ![9/2,9/4,0]
  | .L3 => ![2,2,1,0]
  | .L4 => ![9/4,27/8,27/8,81/32,81/64,0]
  | .L5 => ![9/2,0,0,9/4,9/8,0,9/16,9/16,0,0,9/64,0]
  | .L6 => ![2,4/3,0,0,8/9,32/27,16/27,0,0,64/243,64/243,0]

/-- The six evaluations of §13.2, before any change of type. -/
theorem six_eval (i : Row) :
    HasSum (BBP.Dimension.term i.B i.N (coeff i)) (i.value * Real.pi) := by
  cases i with
  | L1 => exact BBP.Dimension.L1_sum
  | L2 => exact BBP.Dimension.L2_sum
  | L3 => exact BBP.Dimension.L3_sum
  | L4 => exact BBP.Dimension.L4_sum
  | L5 => exact BBP.Dimension.L5_sum
  | L6 => exact BBP.Dimension.L6_sum

#print axioms six_eval

end BBP.Plane
end

-- PlaneSpace.lean
/-!
# The actual fixed-type multiplier space

The plane is imposed on the value. Every summation witness on a given grid
uses one rational coefficient vector. Closure under rational combinations
uses only vectors on that same grid.
-/

noncomputable section
namespace BBP.Plane
open BBP.Transform

def planeSpace : Submodule ℚ ℝ where
  carrier := {x | ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 3}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c,b+d,?_⟩
    push_cast
    ring
  smul_mem' := by
    rintro t x ⟨a,b,rfl⟩
    refine ⟨t*a,t*b,?_⟩
    rw [Rat.smul_def]
    push_cast
    ring

def onGrid (N : ℕ) (B : ℚ) : Submodule ℚ ℝ where
  carrier := {x | ∃ A : ℕ → ℚ, HasSum (term 1 B N A) (x * Real.pi)}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    rw [zero_mul]
    refine (hasSum_zero (β := ℕ) (α := ℝ)).congr_fun ?_
    intro n
    simp [term]
  add_mem' := by
    rintro x y ⟨A,hA⟩ ⟨C,hC⟩
    refine ⟨fun j => A j + C j,?_⟩
    rw [add_mul]
    refine (hA.add hC).congr_fun ?_
    intro n
    simp only [term, Rat.cast_add, add_div, Finset.sum_add_distrib, mul_add]
  smul_mem' := by
    rintro t x ⟨A,hA⟩
    refine ⟨fun j => t * A j,?_⟩
    rw [Rat.smul_def, mul_assoc]
    refine (hA.mul_left (t : ℝ)).congr_fun ?_
    intro n
    simp only [term, Rat.cast_mul, mul_div_assoc, ← Finset.mul_sum]
    ring

/-- Section 13.1. Admissibility conditions on N and B are imposed in
the classification theorem, not on this raw space of sums. -/
def W (N : ℕ) (B : ℚ) : Submodule ℚ ℝ := planeSpace ⊓ onGrid N B

theorem mem_W {N : ℕ} {B : ℚ} {x : ℝ} :
    x ∈ W N B ↔ (∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 3) ∧
    ∃ A : ℕ → ℚ, HasSum (term 1 B N A) (x * Real.pi) := Iff.rfl

theorem W_block {N : ℕ} {B : ℚ} {x : ℝ} (hN : 0 < N) (hB : 1 < |B|)
    (hx : x ∈ W N B) : BBP.Dimension.block B x := by
  obtain ⟨⟨a,b,rfl⟩,h⟩ := mem_W.mp hx
  refine BBP.Dimension.block_iff.mpr ⟨hB,?_,N,hN,h⟩
  have rat (t : ℚ) : IsAlgebraic ℚ (t : ℝ) :=
    ⟨Polynomial.X - Polynomial.C t, (Polynomial.monic_X_sub_C t).ne_zero, by simp⟩
  exact (rat a).add ((rat b).mul BBP.Dimension.sqrt_three_algebraic)

theorem W_mono {L N : ℕ} {D B : ℚ} (hL : 0 < L) (h : Lifts L D N B) :
    W L D ≤ W N B := by
  intro x hx
  obtain ⟨hp,A,hA⟩ := mem_W.mp hx
  exact mem_W.mpr ⟨hp,lift_hasSum hL h hA⟩

theorem old_le_W (N : ℕ) (B : ℚ) : old W N B ≤ W N B :=
  old_le_of_lifts W (fun _ _ _ _ hL _ h => W_mono hL h) N B

/-- Convert the exact finite vector to the one-based function required
for packing and padding, without changing its length or its signed base. -/
theorem fixed_grid {N : ℕ} {B : ℚ} {x : ℝ} {A : Fin N → ℚ}
    (hs : HasSum (BBP.Dimension.term B N A) (x * Real.pi)) :
    x ∈ onGrid N B := by
  let C : ℕ → ℚ := fun r => if hr : r-1 < N then A ⟨r-1,hr⟩ else 0
  have he : BBP.Dimension.term B N (fun i => C (i.val + 1)) = term 1 B N C :=
    BBP.Dimension.term_equiv B N C
  have hc : (fun i : Fin N => C (i.val + 1)) = A := by
    funext i
    simp [C, i.isLt]
  refine ⟨C,?_⟩
  rw [← he, hc]
  exact hs

theorem row_mem_W (i : Row) : i.value ∈ W i.N i.B := by
  refine ⟨?_, fixed_grid (six_eval i)⟩
  have h₁ : (1 : ℝ) ∈ planeSpace := ⟨1,0,by simp⟩
  have h₃ : Real.sqrt 3 ∈ planeSpace := ⟨0,1,by simp⟩
  cases i <;> first | exact h₁ | exact h₃

/-- The forward inclusion in the six-type theorem, for all lengths and bases. -/
theorem supplied_le_W (N : ℕ) (B : ℚ) : supplied N B ≤ W N B := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i,h,rfl⟩
  exact W_mono i.N_pos h (row_mem_W i)

/-- If both directions have already been supplied, the reverse inclusion
needs no exclusion theorem. This applies to every lift of L5. -/
theorem W_of_both {N : ℕ} {B : ℚ} (h₁ : (1 : ℝ) ∈ supplied N B)
    (h₃ : Real.sqrt 3 ∈ supplied N B) :
    W N B = supplied N B ∧ W N B = planeSpace := by
  have hp : planeSpace ≤ supplied N B := by
    rintro x ⟨a,b,rfl⟩
    have h := (supplied N B).add_mem ((supplied N B).smul_mem a h₁)
      ((supplied N B).smul_mem b h₃)
    simpa only [Rat.smul_def, mul_one] using h
  have hw : W N B ≤ planeSpace := inf_le_left
  exact ⟨le_antisymm (hw.trans hp) (supplied_le_W N B),
    le_antisymm hw (hp.trans (supplied_le_W N B))⟩

theorem W_at_lift_L5 {N : ℕ} {B : ℚ} (h : Lifts 12 (-64) N B) :
    W N B = supplied N B ∧ W N B = planeSpace := by
  have p := (proper_row_lift_iff .L3 .L5).mpr ⟨rfl,rfl⟩
  exact W_of_both (mem_supplied .L3 (p.1.trans h)) (mem_supplied .L5 h)

theorem W_at_L5 : W 12 (-64) = planeSpace :=
  (W_at_lift_L5 (lifts_refl _ _)).2

#print axioms mem_W
#print axioms W_block
#print axioms W_mono
#print axioms old_le_W
#print axioms fixed_grid
#print axioms row_mem_W
#print axioms supplied_le_W
#print axioms W_of_both
#print axioms W_at_lift_L5
#print axioms W_at_L5

end BBP.Plane
end

-- Detection.lean
/-!
# Quadratic directions on a signed grid

For the rational coordinate, use exponents 7 and either 19 or 119.
For the sqrt(3) coordinate, use 41 and 119. In either case the first
difference kills the other character. The second difference permits
different endpoints in the same sum to have different stabilizers.
-/
noncomputable section
namespace BBP.Plane

def radius : Radix → ℂ
  | .two => (Real.sqrt 2 : ℂ)
  | .three => (Real.sqrt 3 : ℂ)
  | .threeHalves => (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) / 2
  | .fourThirds => 2 * (Real.sqrt 3 : ℂ) / 3

theorem radius_square (c : Radix) : radius c ^ 2 = (radix c : ℂ) := by
  have h₂ : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h₃ : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases c <;> norm_num [radius,radix,div_pow,mul_pow,h₂,h₃]

def point (z : ℂ) (c : Radix) (d j : ℕ) : ℂ :=
  radius c ^ d * z ^ (120 / M c * j * d)



structure Moves (z : ℂ) (t : ℕ) (σ : AutC) : Prop where
  root : σ z = z ^ t
  imag : σ Complex.I = z ^ (if t = 41 then 0 else 60) * Complex.I
  two : σ (Real.sqrt 2 : ℂ) = z ^ shiftTwo t * (Real.sqrt 2 : ℂ)
  three : σ (Real.sqrt 3 : ℂ) = z ^ shiftThree t * (Real.sqrt 3 : ℂ)

theorem moves_exists {z : ℂ} (hz : IsPrimitiveRoot z 120) {t : ℕ}
    (ht : t = 7 ∨ t = 19 ∨ t = 41 ∨ t = 119) : ∃ σ, Moves z t σ := by
  obtain ⟨σ,h,i,u,v⟩ := action120 hz t ht
  exact ⟨σ,h,i,u,v⟩

variable {z : ℂ} {s t : ℕ} {σ τ : AutC}

lemma Moves.rad (h : Moves z t σ) (c : Radix) :
    σ (radius c) = z ^ shift c t * radius c := by
  cases c <;> simp only [radius,shift,map_div₀,map_mul,map_ofNat,h.two,h.three,pow_add] <;> ring

lemma Moves.fixes (h : Moves z t σ) (hz : IsPrimitiveRoot z 120)
    {c : Radix} {d j : ℕ} (he : fixedPhase c d j t = true) :
    σ (point z c d j) = point z c d j := by
  let r := 120 / M c * j * d
  have hr : (shift c t * d + t * r) % 120 = r % 120 := eq_of_beq he
  have hpow (u : ℕ) : z ^ (u % 120) = z ^ u := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf z u
  have heq : z ^ (shift c t * d + t * r) = z ^ r :=
    (hpow _).symm.trans ((congrArg (fun n => z^n) hr).trans (hpow r))
  rw [point, map_mul,map_pow,h.rad,mul_pow,map_pow,h.root,← pow_mul,← pow_mul,
    mul_right_comm, ← pow_add, heq,mul_comm]

lemma shift_fixed (hz : IsPrimitiveRoot z 120) (σ : AutC) (c : Radix) (t : ℕ) :
    σ (z ^ shift c t) = z ^ shift c t := by
  cases c <;> simp only [shift,shiftTwo,shiftThree,pow_add] <;>
    split_ifs <;> simp [neg120 hz]

lemma commute_point (hz : IsPrimitiveRoot z 120) (hs : Moves z s σ) (ht : Moves z t τ)
    (c : Radix) (d j : ℕ) : τ (σ (point z c d j)) = σ (τ (point z c d j)) := by
  have hr : τ (σ (radius c)) = σ (τ (radius c)) := by
    rw [hs.rad, ht.rad, map_mul, map_mul, shift_fixed hz, shift_fixed hz, hs.rad, ht.rad]
    ring
  have hζ : τ (σ z) = σ (τ z) := by
    rw [hs.root, ht.root, map_pow, map_pow, ht.root, hs.root, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [point, map_mul,map_pow,hr,hζ]

def difference (σ τ : AutC) : ℂ →ₗ[ℚ] ℂ :=
  (τ.toLinearMap - LinearMap.id).comp (σ.toLinearMap - LinearMap.id)

theorem difference_apply (σ τ : AutC) (x : ℂ) :
    difference σ τ x = τ (σ x) - τ x - (σ x - x) := by
  change τ (σ x - x) - (σ x - x) = _
  rw [map_sub]

def powersOf (α : ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range fun n : ℕ => α^n)

theorem difference_vanishes {α : ℂ}
    (hc : τ (σ α) = σ (τ α)) (hf : σ α = α ∨ τ α = α) :
    powersOf α ≤ LinearMap.ker (difference σ τ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  change α ^ n ∈ LinearMap.ker (difference σ τ)
  rw [LinearMap.mem_ker,difference_apply]
  simp only [map_pow]
  rcases hf with h | h
  · rw [h,sub_self,sub_self,sub_self]
  · rw [hc,h,sub_self]

def component (a b : ℚ) : Axis → ℚ
  | .unit => a
  | .surd => b

def target (a b : ℚ) : ℂ := -((a : ℂ) + (b : ℂ) * (Real.sqrt 3 : ℂ)) * Complex.I

theorem detected {c : Radix} {p : Axis} (hz : IsPrimitiveRoot z 120)
    (hs : Moves z (firstTest p) σ) (ht : Moves z (secondTest c p) τ)
    (a b : ℚ) (he : difference σ τ (target a b) = 0) : component a b p = 0 := by
  have h₃ : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  rw [difference_apply] at he
  have eq : difference σ τ (target a b) =
      -4 * (component a b p : ℂ) * (p.value : ℂ) * Complex.I := by
    rw [difference_apply]
    simp only [target,map_mul,map_neg,map_add,map_ratCast,hs.three,hs.imag,ht.imag,ht.three,
      firstTest,secondTest,shiftThree]
    cases p <;> cases c <;>
      norm_num [firstTest,secondTest,shiftThree,component,Axis.value,neg120 hz,
        ht.three,ht.imag] <;> ring
  rw [difference_apply,he] at eq
  have hv : (p.value : ℂ) ≠ 0 := by cases p <;> simp [Axis.value,h₃]
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right Complex.I_ne_zero)).resolve_right hv
  exact_mod_cast ((mul_eq_zero.mp hq).resolve_left (by norm_num))

#print axioms radius_square
#print axioms moves_exists
#print axioms Moves.fixes
#print axioms commute_point
#print axioms difference_vanishes
#print axioms detected
end BBP.Plane
end

-- SixParents.lean
/-!
# A finite test for old values at the six signed grids

Every proper predecessor of a listed grid factors through one of the
thirteen entries below.  This conclusion uses only the signed lift rule.
The tests on the spaces of values at those entries are separate hypotheses.
-/

noncomputable section
namespace BBP.Plane

open BBP.Transform

def parents : Row → List (ℕ × ℚ)
  | .L1 => [(1,-3)]
  | .L2 => [(1,-8), (1,-2)]
  | .L3 => [(2,-4)]
  | .L4 => [(3,-64/27), (2,-64/27), (2,-4/3)]
  | .L5 => [(6,-64), (4,-64), (4,-4)]
  | .L6 => [(6,-729/64), (4,-729/64), (4,-9/4)]

-- Only the four rows of length divisible by three use this function.
private def cubicBase : Row → ℚ
  | .L2 => -2
  | .L4 => -4 / 3
  | .L5 => -4
  | .L6 => -9 / 4
  | _ => 0

private theorem cube_spec (i : Row) (h : 3 ∣ i.N) :
    i.B = (cubicBase i)^3 ∧ cubicBase i < -1 := by
  cases i <;> norm_num [Row.N] at h <;> norm_num [Row.B, cubicBase]

private theorem cube_unique (i : Row) (h : 3 ∣ i.N) {D : ℚ}
    (e : i.B = D^3) : D = cubicBase i := by
  obtain ⟨he, hn⟩ := cube_spec i h
  have hp : 0 < D^2 + D * cubicBase i + (cubicBase i)^2 := by
    nlinarith [sq_nonneg (2*D + cubicBase i), sq_nonneg (cubicBase i + 1)]
  have eq : (D - cubicBase i) * (D^2 + D * cubicBase i + (cubicBase i)^2) = 0 := by
    rw [show (D - cubicBase i) * (D^2 + D * cubicBase i + (cubicBase i)^2) =
      D^3 - (cubicBase i)^3 by ring, ← e, ← he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (ne_of_gt hp))

private theorem parent_table (i : Row) (L : ℕ) (D : ℚ) :
    (L,D) ∈ parents i ↔
      (i.N = 2*L ∧ D = i.B) ∨ (i.N = 3*L ∧ D = i.B) ∨
      (i.N = 3*L ∧ D = cubicBase i) := by
  cases i <;> simp only [parents, Row.N, Row.B, cubicBase,
    List.mem_cons, List.not_mem_nil, Prod.mk.injEq, false_and, false_or, or_false,
    show 2 = 2*L ↔ L = 1 by omega, show 2 ≠ 3*L by omega,
    show 3 ≠ 2*L by omega, show 3 = 3*L ↔ L = 1 by omega,
    show 4 = 2*L ↔ L = 2 by omega, show 4 ≠ 3*L by omega,
    show 6 = 2*L ↔ L = 3 by omega, show 6 = 3*L ↔ L = 2 by omega,
    show 12 = 2*L ↔ L = 6 by omega, show 12 = 3*L ↔ L = 4 by omega]

theorem parent_valid {i : Row} {L : ℕ} {D : ℚ} (p : (L,D) ∈ parents i) :
    0 < L ∧ 1 < |D| ∧ Lifts L D i.N i.B ∧ L < i.N := by
  have hn := i.N_pos
  rcases (parent_table i L D).mp p with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · exact ⟨by omega, i.base_gt,
      ⟨1, 2, by decide, by decide, by simp, by simpa only [one_mul] using e⟩, by omega⟩
  · exact ⟨by omega, i.base_gt,
      ⟨1, 3, by decide, by decide, by simp, by simpa only [one_mul] using e⟩, by omega⟩
  · obtain ⟨hb, neg⟩ := cube_spec i ⟨L,e⟩
    have gt : 1 < |cubicBase i| := by
      rw [abs_of_neg (show cubicBase i < 0 by linarith)]
      linarith
    exact ⟨by omega, gt,
      ⟨3, 1, by decide, by decide, hb, by simpa only [mul_one] using e⟩, by omega⟩

private theorem factor_cases (k : ℕ) (h : k ∣ 12) : k = 1 ∨ k = 3 ∨ 2 ∣ k := by
  have l := Nat.le_of_dvd (show 0 < 12 by decide) h
  have table : ∀ j : Fin 13, j.val ∣ 12 → j.val = 1 ∨ j.val = 3 ∨ 2 ∣ j.val := by
    decide +kernel
  exact table ⟨k,by omega⟩ h

/-- The base exponent is odd and divides twelve.  Exponent three gives
the cubic parent.  At exponent one, factor the padding by two or three. -/
theorem factors_through_parent {i : Row} {L : ℕ} {D : ℚ}
    (h : Lifts L D i.N i.B) (lt : L < i.N) :
    ∃ (l : ℕ) (d : ℚ), (l,d) ∈ parents i ∧ Lifts L D l d := by
  obtain ⟨k,m,hk,hm,hb,en⟩ := h
  have hd : i.N ∣ 12 := by cases i <;> decide
  have kdiv : k ∣ i.N := ⟨m*L, by rw [en, Nat.mul_assoc]⟩
  rcases factor_cases k (dvd_trans kdiv hd) with rfl | rfl | ⟨t,ht⟩
  · rw [pow_one] at hb
    rw [one_mul] at en
    have mdiv : m ∣ i.N := ⟨L,en⟩
    rcases factor_cases m (dvd_trans mdiv hd) with rfl | rfl | ⟨t,ht⟩
    · rw [one_mul] at en
      omega
    · exact ⟨L, D, (parent_table i L D).mpr (.inr (.inl ⟨en, hb.symm⟩)),
        lifts_refl _ _⟩
    · refine ⟨t*L, D, (parent_table i (t*L) D).mpr
        (.inl ⟨by rw [en, ht, Nat.mul_assoc], hb.symm⟩), ?_⟩
      exact ⟨1, t, by decide, by omega, by simp, by simp⟩
  · refine ⟨m*L, D, (parent_table i (m*L) D).mpr
      (.inr (.inr ⟨by rw [en, Nat.mul_assoc], cube_unique i kdiv hb⟩)), ?_⟩
    exact ⟨1, m, by decide, hm, by simp, by simp⟩
  · have hn : i.B < 0 := by cases i <;> norm_num [Row.B]
    exfalso
    apply not_le_of_gt hn
    rw [hb, ht, pow_mul]
    exact pow_nonneg (sq_nonneg D) t

def parentSpace (W : ℕ → ℚ → Submodule ℚ ℝ) (i : Row) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ (L : ℕ) (D : ℚ), (L,D) ∈ parents i ∧ x ∈ W L D}

/-- No global coverage or base-exclusion hypothesis is used here. -/
theorem old_eq_parentSpace (W : ℕ → ℚ → Submodule ℚ ℝ)
    (mono : ∀ L D N B, 0 < L → 1 < |D| → Lifts L D N B → W L D ≤ W N B)
    (i : Row) : old W i.N i.B = parentSpace W i := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨L,D,hl,hd,lift,lt,hx⟩
    obtain ⟨l,d,p,h⟩ := factors_through_parent lift lt
    apply Submodule.subset_span
    exact ⟨l,d,p,mono L D l d hl hd h hx⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨L,D,p,hx⟩
    obtain ⟨hl,hd,lift,lt⟩ := parent_valid p
    apply Submodule.subset_span
    exact ⟨L,D,hl,hd,lift,lt,hx⟩

theorem old_le_iff_parent_tests (W : ℕ → ℚ → Submodule ℚ ℝ)
    (mono : ∀ L D N B, 0 < L → 1 < |D| → Lifts L D N B → W L D ≤ W N B)
    (i : Row) (U : Submodule ℚ ℝ) :
    old W i.N i.B ≤ U ↔ ∀ L D, (L,D) ∈ parents i → W L D ≤ U := by
  rw [old_eq_parentSpace W mono i]
  constructor
  · intro h L D p x hx
    apply h
    apply Submodule.subset_span
    exact ⟨L,D,p,hx⟩
  · intro h
    refine Submodule.span_le.mpr ?_
    rintro x ⟨L,D,p,hx⟩
    exact h L D p hx

/-- For L5 the local bound is the rational line. For each of the other
five rows it is the zero subspace. The tests apply to the whole space at
each parent, so combinations of old values are included. -/
theorem primitive_of_parent_tests (W : ℕ → ℚ → Submodule ℚ ℝ)
    (mono : ∀ L D N B, 0 < L → 1 < |D| → Lifts L D N B → W L D ≤ W N B)
    (i : Row) (hv : i.value ∈ W i.N i.B)
    (tests : ∀ L D, (L,D) ∈ parents i → W L D ≤ inherited i) :
    Primitive W i.N i.B := by
  intro e
  apply value_not_inherited i
  apply (old_le_iff_parent_tests W mono i (inherited i)).mpr tests
  rw [← e]
  exact hv

#print axioms parent_valid
#print axioms factors_through_parent
#print axioms old_eq_parentSpace
#print axioms old_le_iff_parent_tests
#print axioms primitive_of_parent_tests

end BBP.Plane
end

-- LengthOne.lean
/-!
# Length one and the first two primitive types

At length one there is a single real logarithm with rational weight.
Transporting the imaginary parts of the coefficients annihilates that
weight and detects the coefficient of πi.  Baker independence appears
as a hypothesis throughout the exclusion argument.
-/

noncomputable section
namespace BBP.Plane

open BBP.Transform BBP.Coordinates

/-- Common field of algebraic weights for the coordinate projections. -/
private def algebraicField : Subfield ℂ where
  carrier := {z | IsAlgebraic ℚ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' := fun hx hy => IsAlgebraic.add hx hy
  neg_mem' := fun hx => IsAlgebraic.neg hx
  mul_mem' := fun hx hy => IsAlgebraic.mul hx hy
  inv_mem' := fun _ hx => IsAlgebraic.inv hx

private def oneIm : algebraicField →ₗ[ℚ] ℂ where
  toFun z := ((z : ℂ).im : ℂ)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Rat.smul_def]

private theorem oneAlg_real {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (x : ℂ) := by
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨p,hp,?_⟩
  exact (Polynomial.aeval_algHom_apply f x p).trans ((congrArg f he).trans (map_zero f))

private theorem oneAlg_rat (q : ℚ) : IsAlgebraic ℚ ((q : ℝ) : ℂ) :=
  oneAlg_real ⟨Polynomial.X - Polynomial.C q, (Polynomial.monic_X_sub_C q).ne_zero, by simp⟩

/-- A rational multiple of a real logarithm of a positive rational cannot
equal a nonzero algebraic multiple of π under the stated Baker input. -/
theorem rational_log_pi (baker : BakerIndependence) {x : ℝ} (ha : IsAlgebraic ℚ x)
    (q d : ℚ) (hd : 0 < (d : ℝ))
    (e : (q : ℝ) * Real.log d = x * Real.pi) : x = 0 := by
  have ai : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  let a : algebraicField := ⟨((q : ℝ) : ℂ), oneAlg_rat q⟩
  let u : algebraicField := ⟨-(x : ℂ) * Complex.I, (oneAlg_real ha).neg.mul ai⟩
  have dn : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have eq : (∑ _j : Unit, (a : ℂ) * Complex.log ((d : ℝ) : ℂ)) =
      (u : ℂ) * (Real.pi * Complex.I) := by
    rw [Fintype.sum_unique]
    change ((q : ℝ) : ℂ) * Complex.log ((d : ℝ) : ℂ) =
      (-(x : ℂ) * Complex.I) * (Real.pi * Complex.I)
    rw [← Complex.ofReal_log hd.le, ← Complex.ofReal_mul, e, Complex.ofReal_mul]
    rw [show (-(x : ℂ) * Complex.I) * (Real.pi * Complex.I) =
          -((x : ℂ) * Real.pi) * Complex.I^2 by ring, Complex.I_sq]
    ring
  have t := transport_pi (K := algebraicField) baker (fun z => z.property)
    (fun _ : Unit => ((d : ℝ) : ℂ)) (fun _ => dn) (fun _ => oneAlg_rat d)
    (fun _ => a) u oneIm eq
  rw [Fintype.sum_unique] at t
  change ((((q : ℝ) : ℂ).im : ℂ) * Complex.log ((d : ℝ) : ℂ)) =
    (((-(x : ℂ) * Complex.I).im : ℂ) * (Real.pi * Complex.I)) at t
  have h := congrArg Complex.im t.symm
  simp [Complex.mul_im, Real.pi_ne_zero] at h
  exact h

/-- The signed base may be positive or negative. -/
theorem length_one_log {B : ℚ} (hB : 1 < |B|) (A : ℕ → ℚ) :
    0 < ((1 - B⁻¹ : ℚ) : ℝ) ∧
    HasSum (term 1 B 1 A)
      (((-(A 1 * B) : ℚ) : ℝ) * Real.log ((1 - B⁻¹ : ℚ) : ℝ)) := by
  have hb : 1 < |(B : ℝ)| := by exact_mod_cast hB
  have bn : (B : ℝ) ≠ 0 := by
    intro e
    rw [e, abs_zero] at hb
    linarith
  have hi : |(B : ℝ)⁻¹| < 1 := by
    rw [abs_inv, ← one_div]
    exact (div_lt_iff₀ (abs_pos.mpr bn)).mpr (by simpa using hb)
  constructor
  · push_cast
    exact sub_pos.mpr (abs_lt.mp hi).2
  · push_cast
    rw [neg_mul, ← mul_neg]
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one hi).mul_left
      ((A 1 : ℝ) * (B : ℝ))).congr_fun ?_
    intro n
    simp only [term, Finset.Icc_self, Finset.sum_singleton, one_mul,
      Nat.cast_add, Nat.cast_one, pow_succ, pow_zero]
    calc
      _ = ((B : ℝ) * (B : ℝ)⁻¹) *
          (((B : ℝ)⁻¹)^n * ((A 1 : ℝ) / ((n : ℝ)+1))) := by rw [mul_inv_cancel₀ bn, one_mul]
      _ = _ := by ring

theorem W_one_eq_bot (baker : BakerIndependence) {B : ℚ} (hB : 1 < |B|) :
    W 1 B = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  have ha := (W_block (by decide : 0 < 1) hB hx).2.1
  obtain ⟨_,A,hA⟩ := mem_W.mp hx
  obtain ⟨hd,hs⟩ := length_one_log hB A
  rw [Submodule.mem_bot]
  exact rational_log_pi baker ha (-(A 1 * B)) (1 - B⁻¹) hd (hs.unique hA)

private theorem primitive_short (baker : BakerIndependence) (i : Row)
    (small : ∀ L D, (L,D) ∈ parents i → L = 1) :
    Primitive W i.N i.B := by
  apply primitive_of_parent_tests W (fun _ _ _ _ hl _ h => W_mono hl h) i (row_mem_W i)
  intro L D p
  have hd := (parent_valid p).2.1
  rw [small L D p, W_one_eq_bot baker hd]
  exact bot_le

theorem primitive_L1 (baker : BakerIndependence) : Primitive W 2 (-3) := by
  refine primitive_short baker .L1 ?_
  intro L D p
  simp [parents] at p
  exact p.1

theorem primitive_L2 (baker : BakerIndependence) : Primitive W 3 (-8) := by
  refine primitive_short baker .L2 ?_
  intro L D p
  simp [parents] at p
  rcases p with p | p <;> exact p.1

#print axioms length_one_log
#print axioms rational_log_pi
#print axioms W_one_eq_bot
#print axioms primitive_L1
#print axioms primitive_L2

end BBP.Plane
end

-- GaussianPoints.lean
/-!
# Coordinates of the contracted dyadic endpoints

Identify every coordinate in the three rows tested at five with the
corresponding point on the complex circle. The argument is rπ/60
because r is the residue of the contracted phase modulo 120.
-/

noncomputable section
namespace BBP.Plane.Five

open Real

def Point.value (p : Point) : ℂ :=
  ((p.x : ℝ) : ℂ) + (((p.y : ℝ) * √(p.s : ℝ) : ℝ) : ℂ) * Complex.I

private theorem row_cases {d r : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5) (hr : r ∈ row d) :
    (d = 2 ∧ (r = 0 ∨ r = 20 ∨ r = 30 ∨ r = 60 ∨ r = 90 ∨ r = 100)) ∨
    (d = 3 ∧ (r = 15 ∨ r = 30 ∨ r = 90 ∨ r = 105)) ∨
    (d = 5 ∧ (r = 15 ∨ r = 105)) := by
  rcases hd with rfl | rfl | rfl
  · change r ∈ [0, 20, 30, 60, 90, 100] at hr
    exact Or.inl ⟨rfl, by simpa using hr⟩
  · change r ∈ [15, 30, 90, 105] at hr
    exact Or.inr (Or.inl ⟨rfl, by simpa using hr⟩)
  · change r ∈ [15, 105] at hr
    exact Or.inr (Or.inr ⟨rfl, by simpa using hr⟩)

set_option maxHeartbeats 1600000 in
private theorem cartesian {d r : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5) (hr : r ∈ row d) :
    ((coord d r).x : ℝ) = (√2) ^ d * cos (r * π / 60) ∧
    ((coord d r).y : ℝ) * √((coord d r).s : ℝ) = (√2) ^ d * sin (r * π / 60) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2) ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  have h5 : (√2) ^ 5 = 4 * √2 := by
    calc
      (√2) ^ 5 = ((√2) ^ 2) ^ 2 * √2 := by ring
      _ = 4 * √2 := by rw [h2]; ring
  have h15 : 15 * π / 60 = π / 4 := by ring
  have h20 : 20 * π / 60 = π / 3 := by ring
  have h30 : 30 * π / 60 = π / 2 := by ring
  have h60 : 60 * π / 60 = π := by ring
  have h90 : 90 * π / 60 = 2 * π - π / 2 := by ring
  have h100 : 100 * π / 60 = 2 * π - π / 3 := by ring
  have h105 : 105 * π / 60 = 2 * π - π / 4 := by ring
  rcases row_cases hd hr with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    norm_num [coord, h2, h3, h5, h15, h20, h30, h60, h90, h100, h105,
      Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  all_goals nlinarith [h2]

theorem coord_exact {d r : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5) (hr : r ∈ row d) :
    (coord d r).value = (↑(√2) : ℂ) ^ d *
      Complex.exp (((r * π / 60 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hx, hy⟩ := cartesian hd hr
  rw [Point.value, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow, hx, hy, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

#print axioms coord_exact

end BBP.Plane.Five
end

-- Classification.lean
/-!
# Six primitive types, conditional on the analytic reduction

The four-radix theorem, the signed logarithmic reduction and the dimension
bound on one sector are explicit inputs. No hypothesis mentions the
six lifts, a direction test, primitivity, or the desired equality of spaces.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates

/-- The multiplier on the real side before multiplying by π. -/
def realValue (a b : ℚ) : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 3

/-- Signed support data from the reduction to radical order one.
An image residue r is used only once. Missing residues have weight zero.
The coefficient of πi is the requested multiplier divided by i. -/
structure GridData (c : Radix) (N : ℕ) (B a b : ℚ) (r : ℕ) where
  d : ℕ
  l : ℕ
  e : ℕ
  pos : 0 < r
  mult : 0 < l
  length_eq : d * N = 2 * r * l
  sign_eq : B = (-1 : ℚ)^e * radix c ^ r
  shortened : realValue a b ∈ W (2*r) B
  z : ℂ
  prim : IsPrimitiveRoot z 120
  K : Subfield ℂ
  alg : ∀ x : K, IsAlgebraic ℚ (x : ℂ)
  w : ℕ → K
  u : K
  target_eq : (u : ℂ) = target a b
  δ : Fin (M c) → ℂ
  nz : ∀ i, δ i ≠ 0
  algebraic : ∀ i, IsAlgebraic ℚ (δ i)
  logs : (∑ i : Fin (M c), (w i.val : ℂ) * Complex.log (δ i)) =
    (u : ℂ) * (Real.pi * Complex.I)
  support : ∀ i : Fin (M c), (w i.val : ℂ) ≠ 0 →
    ∃ j, FullCoset c d j ∧ d*j % M c = i.val ∧
      (z ^ ((120 / M c) * j)) ^ (2*r) = (-1 : ℂ)^e ∧
      δ i = 1 - (point z c d j)⁻¹ ∧ (w i.val : ℂ) ∈ powersOf (point z c d j)
  balance : c = .two → FiveBalance d (fun i => (w i : ℂ))

/-- Only nonzero plane multipliers at the four given radices enter this input. -/
def SignedReduction : Prop :=
  ∀ (c : Radix) (N : ℕ) (B a b : ℚ) (r : ℕ), 0 < N → 1 < |B| →
    0 < r → |B| = radix c ^ r →
    realValue a b ∈ W N B → realValue a b ≠ 0 → Nonempty (GridData c N B a b r)

/-- A smaller sector than the full family at 3/2. -/
def orderOne32 : Submodule ℚ ℝ := Submodule.span ℚ
  {x | ∃ r : ℕ, 0 < r ∧ ∃ B : ℚ, |B| = (3/2 : ℚ)^r ∧ x ∈ W (2*r) B}

def SectorBound : Prop :=
  FiniteDimensional ℚ ↥orderOne32 ∧ Module.finrank ℚ ↥orderOne32 ≤ 1

theorem one_in_sector : (1 : ℝ) ∈ orderOne32 := by
  apply Submodule.subset_span
  exact ⟨6,by decide,-729/64,by norm_num,row_mem_W .L6⟩

theorem sector_rational (bound : SectorBound) {a b : ℚ}
    (hx : realValue a b ∈ orderOne32) : b = 0 := by
  let : FiniteDimensional ℚ ↥orderOne32 := bound.1
  let U := Submodule.span ℚ ({1} : Set ℝ)
  have sub : U ≤ orderOne32 := by
    apply Submodule.span_le.mpr
    intro x h
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ one_in_sector
  have um : (1 : ℝ) ∈ U := Submodule.subset_span (Set.mem_singleton (1:ℝ))
  let : Nontrivial ↥U := ⟨⟨⟨1,um⟩,0,fun h => one_ne_zero (congrArg (fun x : U => (x:ℝ)) h)⟩⟩
  have hu : 1 ≤ Module.finrank ℚ ↥U := Module.finrank_pos
  have he := Submodule.eq_of_le_of_finrank_le sub (bound.2.trans hu)
  rw [← he] at hx
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hx
  rw [Rat.smul_def,mul_one,realValue] at hq
  by_contra hb
  have hn : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
  apply irr
  refine ⟨(q-a)/b,?_⟩
  push_cast
  apply (div_eq_iff hn).mpr
  linarith

variable {c : Radix} {N r : ℕ} {B a b : ℚ}

theorem GridData.direction (g : GridData c N B a b r)
    (baker : BakerIndependence) (p : Axis) (ha : c = .threeHalves → p = .unit)
    (hne : component a b p ≠ 0) : p.value ∈ supplied N B := by
  obtain ⟨σ,hs⟩ := moves_exists g.prim (t := firstTest p) (by cases p <;> decide)
  obtain ⟨τ,ht⟩ := moves_exists g.prim (t := secondTest c p) (by cases c <;> cases p <;> decide)
  have hw := weight_span baker g.alg g.δ g.nz g.algebraic
    (fun i : Fin (M c) => g.w i.val) g.u g.logs
  rw [g.target_eq] at hw
  by_contra hnot
  apply hne
  apply detected g.prim hs ht a b
  have sub : Submodule.span ℚ (Set.range fun i : Fin (M c) => (g.w i.val : ℂ)) ≤
      LinearMap.ker (difference σ τ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : (g.w i.val : ℂ) = 0
    · change (g.w i.val : ℂ) ∈ LinearMap.ker (difference σ τ)
      rw [hi]
      exact (LinearMap.ker (difference σ τ)).zero_mem
    obtain ⟨j,hj,he,hgrid,_,hpoly⟩ := g.support i hi
    have hg : ¬ Gaussian c g.d j := by
      apply gaussian_exclusion g.balance
      rw [he]
      exact hi
    have hf : σ (point g.z c g.d j) = point g.z c g.d j ∨
        τ (point g.z c g.d j) = point g.z c g.d j := by
      by_cases h₁ : fixedPhase c g.d j (firstTest p) = true
      · exact Or.inl (hs.fixes g.prim h₁)
      by_cases h₂ : fixedPhase c g.d j (secondTest c p) = true
      · exact Or.inr (ht.fixes g.prim h₂)
      exact False.elim (hnot (routed_lift g.pos g.mult g.length_eq hj g.prim hgrid
        g.sign_eq (find_route ha hj hg h₁ h₂)))
    exact difference_vanishes (commute_point g.prim hs ht _ _ _) hf hpoly
  exact LinearMap.mem_ker.mp (sub hw)

theorem GridData.supplied_value (g : GridData c N B a b r)
    (baker : BakerIndependence) (bound : SectorBound) :
    realValue a b ∈ supplied N B := by
  have hu : (a : ℝ) ∈ supplied N B := by
    by_cases ha : a = 0
    · rw [ha,Rat.cast_zero]
      exact (supplied N B).zero_mem
    have hm : (1 : ℝ) ∈ supplied N B := g.direction baker .unit (fun _ => rfl) ha
    simpa only [Rat.smul_def, mul_one] using (supplied N B).smul_mem a hm
  have hv : (b : ℝ) * Real.sqrt 3 ∈ supplied N B := by
    by_cases hb : b = 0
    · rw [hb,Rat.cast_zero,zero_mul]
      exact (supplied N B).zero_mem
    have hnot : c = .threeHalves → Axis.surd = .unit := by
      intro hc
      subst c
      apply False.elim
      apply hb
      apply sector_rational (a := a) bound
      refine Submodule.subset_span ⟨r,g.pos,B,?_,g.shortened⟩
      rw [g.sign_eq,abs_mul,abs_pow,abs_pow]
      norm_num [radix]
    have hm : Real.sqrt 3 ∈ supplied N B := g.direction baker .surd hnot hb
    simpa only [Rat.smul_def] using (supplied N B).smul_mem b hm
  exact (supplied N B).add_mem hu hv

theorem six_type_space (baker : BakerIndependence) (four : BBP.Dimension.fourRadices)
    (red : SignedReduction) (bound : SectorBound)
    (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < |B|) :
    W N B = supplied N B := by
  apply le_antisymm _ (supplied_le_W N B)
  intro x hx
  by_cases h : x = 0
  · rw [h]
    exact (supplied N B).zero_mem
  have ex := four B x (W_block hn hb hx) h
  obtain ⟨⟨a,b,e⟩,_⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  have finish (c : Radix) (hc : BBP.Dimension.powerOf (radix c) B) :
      realValue a b ∈ supplied N B := by
    obtain ⟨r,hr,he⟩ := hc
    obtain ⟨g⟩ := red c N B a b r hn hb hr he hx h
    exact g.supplied_value baker bound
  rcases ex with h₂ | h₃ | h₃₂ | h₄₃
  · exact finish .two h₂
  · exact finish .three h₃
  · exact finish .threeHalves h₃₂
  · exact finish .fourThirds h₄₃

theorem six_primitive_types (baker : BakerIndependence) (four : BBP.Dimension.fourRadices)
    (red : SignedReduction) (bound : SectorBound)
    (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < |B|) :
    Primitive W N B ↔ ∃ i : Row, N = i.N ∧ B = i.B :=
  primitive_iff W (six_type_space baker four red bound) hn hb

#print axioms one_in_sector
#print axioms sector_rational
#print axioms GridData.direction
#print axioms GridData.supplied_value
#print axioms six_type_space
#print axioms six_primitive_types
end BBP.Plane
end

-- QuarterAngles.lean
/-!
# The four principal logarithm arguments at radix 3/2

All four points are written on the same 120th-root grid as the character
calculation. The positive real part of 1 − α⁻¹ fixes the branch before
doubling its argument.
-/

noncomputable section
namespace BBP.Plane
open Real

def standardRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 120)

private def quarterNode (t s : ℝ) : ℂ := ⟨(3+t)/4,s*(3-t)/4⟩

private theorem point32_polar (j : ℕ) :
    point standardRoot .threeHalves 1 j =
      ((√3 * √2 / 2 : ℝ) : ℂ) * Complex.exp (((j * π / 12 : ℝ) : ℂ) * Complex.I) := by
  rw [point, pow_one, radius, standardRoot, ← Complex.exp_natCast_mul,
    show 120 / M .threeHalves * j * 1 = 5 * j by norm_num [M]]
  push_cast
  congr 2
  ring

set_option maxHeartbeats 1500000 in
private theorem point32_coords (j : ℕ) (hj : j = 1 ∨ j = 5 ∨ j = 19 ∨ j = 23) :
    point standardRoot .threeHalves 1 j =
      quarterNode (if j = 1 ∨ j = 23 then √3 else -√3) (if j < 12 then 1 else -1) := by
  have h₂ : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃ : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (√2) ^ 2 * (√3) ^ 2 = 6 := by rw [h₂,h₃]; norm_num
  have hq : (√2) ^ 2 * √3 = 2 * √3 := by rw [h₂]
  have a1 : π / 12 = π / 4 - π / 6 := by ring
  have a5 : 5 * π / 12 = π / 4 + π / 6 := by ring
  have a19 : 19 * π / 12 = 2 * π - (π / 4 + π / 6) := by ring
  have a23 : 23 * π / 12 = 2 * π - (π / 4 - π / 6) := by ring
  rw [point32_polar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  all_goals
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]
    rcases hj with rfl | rfl | rfl | rfl
  all_goals
    norm_num [quarterNode,a1,a5,a19,a23,Real.cos_sub,Real.sin_sub,Real.cos_add,
      Real.sin_add,Real.cos_two_pi,Real.sin_two_pi,Real.cos_pi_div_four,
      Real.sin_pi_div_four,Real.cos_pi_div_six,Real.sin_pi_div_six]; linarith

private theorem quarterNode_inv (t s : ℝ) (ht : t ^ 2 = 3) (hs : s = 1 ∨ s = -1) :
    (quarterNode t s)⁻¹ = (⟨(3+t)/6,-s*(3-t)/6⟩ : ℂ) := by
  have he : quarterNode t s * (⟨(3+t)/6,-s*(3-t)/6⟩ : ℂ) = 1 := by
    rcases hs with rfl | rfl <;> apply Complex.ext <;>
      norm_num [quarterNode,Complex.mul_re,Complex.mul_im] <;> nlinarith
  have hn : quarterNode t s ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact zero_ne_one he
  calc
    _ = (quarterNode t s)⁻¹ * (quarterNode t s * (⟨(3+t)/6,-s*(3-t)/6⟩ : ℂ)) := by
      rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

private theorem quarterNode_arg (t s : ℝ) (ht : t ^ 2 = 3) (hs : s = 1 ∨ s = -1) :
    (1 - (quarterNode t s)⁻¹).arg = s * (π / 4) := by
  rw [quarterNode_inv t s ht hs]
  let z : ℂ := 1 - (⟨(3+t)/6,-s*(3-t)/6⟩ : ℂ)
  have hp : 0 < z.re := by
    norm_num [z]
    nlinarith [sq_nonneg (t - 3)]
  change z.arg = _
  rcases hs with rfl | rfl
  · have h : (z*z).arg = π/2 := by
      apply Complex.arg_eq_pi_div_two_iff.mpr
      constructor <;> norm_num [z,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [sq_nonneg (t - 2)]
    rw [BBP.Dimension.addArg hp hp] at h
    linarith
  · have h : (z*z).arg = -(π/2) := by
      apply Complex.arg_eq_neg_pi_div_two_iff.mpr
      constructor <;> norm_num [z,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [sq_nonneg (t - 2)]
    rw [BBP.Dimension.addArg hp hp] at h
    linarith

theorem angle32 (j : ℕ) (hj : j = 1 ∨ j = 5 ∨ j = 19 ∨ j = 23) :
    (Complex.log (1 - (point standardRoot .threeHalves 1 j)⁻¹)).im =
      if j < 12 then Real.pi / 4 else -(Real.pi / 4) := by
  have h₃ : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : (if j = 1 ∨ j = 23 then √3 else -√3) ^ 2 = 3 := by
    split_ifs <;> simp [h₃]
  have hs : (if j < 12 then (1 : ℝ) else -1) = 1 ∨
      (if j < 12 then (1 : ℝ) else -1) = -1 := by split_ifs <;> simp
  rw [Complex.log_im, point32_coords j hj, quarterNode_arg _ _ ht hs]
  split_ifs <;> simp

#print axioms angle32

end BBP.Plane
end

-- Sharper.lean
/-!
# The 3/2 sector without a dimension input

The polynomial of the short block is common to its four nonreal
endpoints. The 41st-power automorphism exchanges the members of each
same-argument pair. Applying Baker transport to the imaginary part
of the difference of the weights eliminates the sqrt(3) coefficient.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates

def fourAngles (j : ℕ) : Prop := j = 1 ∨ j = 5 ∨ j = 19 ∨ j = 23

variable {N r : ℕ} {B a b : ℚ}

def Coherent32 (g : GridData .threeHalves N B a b r) : Prop :=
  g.d = 1 ∧ g.z = standardRoot ∧
  ∃ P : Polynomial ℚ, ∀ j, fourAngles j →
    (g.w j : ℂ) = Polynomial.aeval (point g.z .threeHalves 1 j) P

/-- Retain the polynomial and use the standard complex embedding on the
uncontracted 3/2 grid. The four positions are all on the signed grid
together or all absent, in which case one can use the zero polynomial. -/
def PolynomialReduction : Prop :=
  ∀ (c : Radix) (N : ℕ) (B a b : ℚ) (r : ℕ), 0 < N → 1 < |B| →
    0 < r → |B| = radix c ^ r → realValue a b ∈ W N B → realValue a b ≠ 0 →
    ∃ g : GridData c N B a b r, ∀ h : c = .threeHalves, N = 2*r → Coherent32 (h ▸ g)

theorem drop_polynomial (red : PolynomialReduction) : SignedReduction := by
  intro c N B a b r hN hB hr hpow hx hn
  obtain ⟨g,_⟩ := red c N B a b r hN hB hr hpow hx hn
  exact ⟨g⟩

variable {z : ℂ} {σ : AutC}

private theorem swap_point (hz : IsPrimitiveRoot z 120) (hs : Moves z 41 σ)
    (j k : ℕ) (h : (60 + 41 * (5 * j)) % 120 = 5*k) :
    σ (point z .threeHalves 1 j) = point z .threeHalves 1 k := by
  have hm (e : ℕ) : z ^ (e % 120) = z ^ e := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf _ _
  have he : z^(60 + 41 * (5 * j)) = z^(5*k) := (hm _).symm.trans (congrArg (z ^ ·) h)
  simp only [point, pow_one, Nat.mul_one, map_mul, map_pow, hs.root, hs.rad]
  change z^60 * radius .threeHalves * (z^41)^(5*j) = radius .threeHalves * z^(5*k)
  rw [← pow_mul, mul_right_comm, ← pow_add, he, mul_comm]

private def deltaIm (σ : AutC) : ℂ →ₗ[ℚ] ℝ where
  toFun x := (σ x).im - x.im
  map_add' x y := by simp; ring
  map_smul' q x := by simp [Rat.smul_def]; ring

private def weightMap (σ : AutC) (K : Subfield ℂ) : K →ₗ[ℚ] ℂ where
  toFun x := (deltaIm σ x : ℂ)
  map_add' x y := by simp
  map_smul' q x := by simp [Rat.smul_def, deltaIm]; ring

private theorem real_fixed {x : ℂ} {u v : ℝ}
    (hu : x = (u : ℂ)) (hv : σ x = (v : ℂ)) :
    powersOf x ≤ LinearMap.ker (deltaIm σ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  change (σ (x ^ n)).im - (x ^ n).im = 0
  rw [map_pow,hv,hu,← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.ofReal_im, sub_self]

private theorem real_cases (hz : IsPrimitiveRoot z 120) (hs : Moves z 41 σ)
    (j : ℕ) (hj : j = 0 ∨ j = 12) :
    powersOf (point z .threeHalves 1 j) ≤ LinearMap.ker (deltaIm σ) := by
  let u := Real.sqrt 3 * Real.sqrt 2 / 2
  have hr : radius .threeHalves = (u : ℂ) := by simp [radius,u]
  have hv : σ (radius .threeHalves) = ((-u : ℝ) : ℂ) := by
    rw [hs.rad, show shift .threeHalves 41 = 60 from rfl, neg120 hz,hr]
    simp
  rcases hj with rfl|rfl
  · change powersOf (radius .threeHalves ^ 1 * z ^ 0) ≤ _
    rw [pow_one, pow_zero,mul_one]
    exact real_fixed hr hv
  · change powersOf (radius .threeHalves ^ 1 * z ^ 60) ≤ _
    rw [pow_one,neg120 hz,mul_neg_one]
    exact real_fixed (u := -u) (v := u) (by rw [hr]; simp) (by rw [map_neg,hv]; simp)

private theorem pair_cancel (g : GridData .threeHalves N B a b r)
    (hc : Coherent32 g) (hs : Moves g.z 41 σ)
    (j k : ℕ) (hj : fourAngles j) (hk : fourAngles k)
    (h : (60 + 41*(5*j)) % 120 = 5*k) (h' : (60 + 41*(5*k)) % 120 = 5*j) :
    deltaIm σ (g.w j) + deltaIm σ (g.w k) = 0 := by
  obtain ⟨P,hP⟩ := hc.2.2
  have step (m n : ℕ) (hm : fourAngles m) (hn : fourAngles n)
      (hp : (60 + 41*(5*m)) % 120 = 5*n) :
      σ (g.w m : ℂ) = (g.w n : ℂ) := by
    rw [hP m hm,hP n hn,← swap_point g.prim hs m n hp]
    exact (Polynomial.aeval_algHom_apply σ.toAlgHom (point g.z .threeHalves 1 m) P).symm
  change (σ (g.w j : ℂ)).im - (g.w j : ℂ).im +
    ((σ (g.w k : ℂ)).im - (g.w k : ℂ).im) = 0
  rw [step j k hj hk h,step k j hk hj h']
  ring

private theorem cancel_sum (g : GridData .threeHalves N B a b r)
    (hc : Coherent32 g) (hs : Moves g.z 41 σ) :
    (∑ i : Fin (M .threeHalves),
      deltaIm σ (g.w i.val) * (Complex.log (g.δ i)).im) = 0 := by
  let f := fun i : Fin 24 => deltaIm σ (g.w i.val) * (Complex.log (g.δ i)).im
  let S : Finset (Fin 24) := {1,5,19,23}
  have hh (i : Fin 24) (hi : (g.w i.val : ℂ) ≠ 0) :
      i.val ∈ phases .threeHalves ∧ g.δ i = 1 - (point g.z .threeHalves 1 i.val)⁻¹ := by
    obtain ⟨j,hj,e,_,hδ,_⟩ := g.support i hi
    rw [hc.1,one_mul,Nat.mod_eq_of_lt hj.2.2.1] at e
    subst j
    rw [hc.1] at hδ
    exact ⟨phase_mem hj,hδ⟩
  have mem (i : Fin 24) : i ∈ S ↔ fourAngles i.val := by
    unfold S fourAngles
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rfl
  have zero (i : Fin 24) (_ : i ∈ Finset.univ) (hi : i ∉ S) : f i = 0 := by
    unfold f
    by_cases he : (g.w i.val : ℂ) = 0
    · rw [he,map_zero,zero_mul]
    have hphase := (hh i he).1
    have real : i.val = 0 ∨ i.val = 12 := by
      have hj := mt (mem i).mpr hi
      change i.val ∈ [0,1,5,12,23,19] at hphase
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hphase
      unfold fourAngles at hj
      omega
    obtain ⟨j,hj,e,_,_,hp⟩ := g.support i he
    rw [hc.1,one_mul,Nat.mod_eq_of_lt hj.2.2.1] at e
    subst j
    rw [hc.1] at hp
    rw [LinearMap.mem_ker.mp (real_cases g.prim hs i.val real hp),zero_mul]
  have term (i : Fin 24) (hi : i ∈ S) :
      f i = deltaIm σ (g.w i.val) * (if i.val < 12 then Real.pi/4 else -(Real.pi/4)) := by
    unfold f
    by_cases he : (g.w i.val : ℂ) = 0
    · rw [he,map_zero,zero_mul,zero_mul]
    rw [(hh i he).2, hc.2.1, angle32 _ ((mem i).mp hi)]
  change ∑ i : Fin 24, f i = 0
  rw [← Finset.sum_subset (Finset.subset_univ S) zero]
  have h₁ := pair_cancel g hc hs 1 5 (by unfold fourAngles; decide)
    (by unfold fourAngles; decide) (by decide) (by decide)
  have h₂ := pair_cancel g hc hs 19 23 (by unfold fourAngles; decide)
    (by unfold fourAngles; decide) (by decide) (by decide)
  unfold S
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton,term 1 (by unfold S; decide),
    term 5 (by unfold S; decide),term 19 (by unfold S; decide),term 23 (by unfold S; decide)]
  change deltaIm σ (g.w 1) * (Real.pi/4) + (deltaIm σ (g.w 5) * (Real.pi/4) +
    (deltaIm σ (g.w 19) * -(Real.pi/4) + deltaIm σ (g.w 23) * -(Real.pi/4))) = 0
  linear_combination (Real.pi/4) * h₁ - (Real.pi/4) * h₂

theorem sector_no_surd (baker : BakerIndependence)
    (g : GridData .threeHalves N B a b r) (hc : Coherent32 g) : b = 0 := by
  obtain ⟨σ,hs⟩ := moves_exists g.prim (t := 41) (by decide)
  have ht := transport_pi baker g.alg g.δ g.nz g.algebraic
    (fun i : Fin (M .threeHalves) => g.w i.val) g.u (weightMap σ g.K) g.logs
  have hi := congrArg Complex.im ht
  change (∑ i : Fin (M .threeHalves), (deltaIm σ (g.w i.val) : ℂ) *
      Complex.log (g.δ i)).im =
      ((deltaIm σ g.u : ℂ) * (Real.pi * Complex.I)).im at hi
  simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul, add_zero, Complex.I_im, mul_one, cancel_sum g hc hs] at hi
  have hv := (mul_eq_zero.mp hi.symm).resolve_right Real.pi_ne_zero
  rw [g.target_eq] at hv
  have hv' : deltaIm σ (target a b) = 2 * (b : ℝ) * Real.sqrt 3 := by
    change (σ (target a b)).im - (target a b).im = _
    simp [target,hs.three,hs.imag,shiftThree,neg120 g.prim,Complex.mul_im]
    ring
  rw [hv'] at hv
  have hb := (mul_eq_zero.mp hv).resolve_right (by positivity)
  exact_mod_cast ((mul_eq_zero.mp hb).resolve_left (by norm_num))

theorem sector_line (baker : BakerIndependence) (red : PolynomialReduction) :
    orderOne32 = Submodule.span ℚ ({1} : Set ℝ) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨r,hr,B,hB,hx⟩
    by_cases h0 : x = 0
    · subst x
      exact Submodule.zero_mem _
    obtain ⟨⟨a,b,e⟩,_⟩ := mem_W.mp hx
    change x = realValue a b at e
    subst x
    have hb : 1 < |B| := by
      rw [hB]
      exact one_lt_pow₀ (by norm_num) hr.ne'
    obtain ⟨g,hg⟩ := red .threeHalves (2*r) B a b r (by positivity) hb hr hB hx h0
    have he := sector_no_surd baker g (hg rfl rfl)
    apply Submodule.mem_span_singleton.mpr
    exact ⟨a, by simp [realValue,he,Rat.smul_def]⟩
  · refine Submodule.span_le.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact one_in_sector

theorem sector_bound_of_weights (baker : BakerIndependence) (red : PolynomialReduction) :
    SectorBound := by
  unfold SectorBound
  rw [sector_line baker red]
  exact ⟨inferInstance, le_of_eq (finrank_span_singleton (K := ℚ) (one_ne_zero : (1:ℝ) ≠ 0))⟩

theorem plane_classification (baker : BakerIndependence)
    (four : BBP.Dimension.fourRadices) (red : PolynomialReduction)
    (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < |B|) :
    W N B = supplied N B ∧
    (Primitive W N B ↔ ∃ i : Row, N = i.N ∧ B = i.B) := by
  have h := sector_bound_of_weights baker red
  exact ⟨six_type_space baker four (drop_polynomial red) h N B hn hb,
    six_primitive_types baker four (drop_polynomial red) h N B hn hb⟩

#print axioms drop_polynomial
#print axioms sector_no_surd
#print axioms sector_line
#print axioms sector_bound_of_weights
#print axioms plane_classification
end BBP.Plane
end

-- LocalTypes.lean
/-!
# Local primitivity and global exhaustiveness

To certify the six positive cases one needs no reduction for other
radices, no global upper bound and no dimension estimate at radix 3/2.
Only ten shorter grids remain after length one. One of these,
(4,-4), already has a rational value and must be tested modulo that line.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates

def parentRadix : Row → Radix
  | .L1 => .three
  | .L4 => .fourThirds
  | .L6 => .threeHalves
  | _ => .two

def parentExponent (D : ℚ) : ℕ :=
  if D = -64 ∨ D = -729/64 then 6
  else if D = -4 ∨ D = -9/4 then 2
  else if D = -8 ∨ D = -64/27 then 3
  else 1

theorem parent_scale {i : Row} {L : ℕ} {D : ℚ} (h : (L,D) ∈ parents i) :
    0 < parentExponent D ∧ |D| = radix (parentRadix i) ^ parentExponent D ∧
    (parentRadix i = .threeHalves → L < 2 * parentExponent D ∨ parentExponent D < 6) := by
  let valid : ℕ × ℚ → Bool := fun p => decide (0 < parentExponent p.2 ∧
    |p.2| = radix (parentRadix i) ^ parentExponent p.2 ∧
    (parentRadix i = .threeHalves → p.1 < 2 * parentExponent p.2 ∨ parentExponent p.2 < 6))
  have good : (parents i).all valid = true := by
    unfold valid
    cases i <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp good (L,D) h)

/-- The local analytic input is restricted to the ten nontrivial parents. -/
def ParentReduction : Prop :=
  ∀ i L D, (L,D) ∈ parents i → 1 < L → ∀ a b : ℚ,
    realValue a b ∈ W L D → realValue a b ≠ 0 →
    Nonempty (GridData (parentRadix i) L D a b (parentExponent D))

theorem restrict_parents (red : SignedReduction) : ParentReduction := by
  intro i L D hp _ a b hx hn
  obtain ⟨hl,hd,_⟩ := parent_valid hp
  obtain ⟨hr,he,_⟩ := parent_scale hp
  exact red _ _ _ _ _ _ hl hd hr he hx hn

private theorem short_fixed {d j r N l e : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z 120) (hr : 0 < r) (hl : 0 < l)
    (hN : d*N = 2*r*l) (short : N < 2*r ∨ r < 6)
    (hp : FullCoset .threeHalves d j)
    (hs : (z ^ ((120 / M .threeHalves) * j)) ^ (2*r) = (-1 : ℂ)^e) :
    fixedPhase .threeHalves d j 119 = true := by
  rcases (show 1 ≤ d from hp.1).eq_or_lt with h | h
  · subst d
    have hj : (phases .threeHalves).all (fun k =>
        fixedPhase .threeHalves 1 k 119 || decide (orderSq .threeHalves k = 12)) = true := by
      decide +kernel
    have htest := List.all_eq_true.mp hj j (phase_mem hp)
    rcases Bool.or_eq_true_iff.mp htest with he | he
    · exact he
    have ho : orderSq .threeHalves j = 12 := of_decide_eq_true he
    obtain ⟨k,hk,_⟩ := signed_order_of_grid hz hp (by omega) hs
    rw [ho] at hk
    have hl' := Nat.mul_le_mul_left (2*r) (show 1 ≤ l from hl)
    omega
  · have check : (survivors .threeHalves).all (fun p =>
        fixedPhase .threeHalves p.1 p.2 119) = true := by decide +kernel
    exact List.all_eq_true.mp check (d,j) (survivor_mem hp h)

theorem short_no_surd {N r : ℕ} {B a b : ℚ} (baker : BakerIndependence)
    (g : GridData .threeHalves N B a b r) (short : N < 2*r ∨ r < 6) : b = 0 := by
  obtain ⟨σ,hs⟩ := moves_exists g.prim (t := 41) (by decide)
  obtain ⟨τ,ht⟩ := moves_exists g.prim (t := 119) (by decide)
  have hw := weight_span baker g.alg g.δ g.nz g.algebraic
    (fun i : Fin (M .threeHalves) => g.w i.val) g.u g.logs
  rw [g.target_eq] at hw
  apply detected (p := .surd) (c := .threeHalves) g.prim hs ht a b
  have sub : Submodule.span ℚ (Set.range fun i : Fin (M .threeHalves) => (g.w i.val : ℂ)) ≤
      LinearMap.ker (difference σ τ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : (g.w i.val : ℂ) = 0
    · change (g.w i.val : ℂ) ∈ LinearMap.ker (difference σ τ)
      rw [hi]
      exact (LinearMap.ker (difference σ τ)).zero_mem
    obtain ⟨j,hj,_,hg,_,hp⟩ := g.support i hi
    have hf := ht.fixes g.prim (short_fixed g.prim g.pos g.mult g.length_eq short hj hg)
    exact difference_vanishes (commute_point g.prim hs ht _ _ _) (Or.inr hf) hp
  exact LinearMap.mem_ker.mp (sub hw)

theorem parent_inclusion (baker : BakerIndependence) (red : ParentReduction)
    {i : Row} {L : ℕ} {D : ℚ} (hp : (L,D) ∈ parents i) :
    W L D ≤ supplied L D := by
  obtain ⟨hl,hd,_⟩ := parent_valid hp
  rcases (show 1 ≤ L from hl).eq_or_lt with he | hL
  · subst L
    rw [W_one_eq_bot baker hd]
    exact bot_le
  intro x hx
  by_cases h0 : x = 0
  · subst x
    exact Submodule.zero_mem _
  obtain ⟨⟨a,b,e⟩,_⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  obtain ⟨g⟩ := red i L D hp hL a b hx h0
  have hu : (a : ℝ) ∈ supplied L D := by
    by_cases ha : a = 0
    · rw [ha,Rat.cast_zero]
      exact Submodule.zero_mem _
    have hm : (1:ℝ) ∈ supplied L D := g.direction baker .unit (fun _ => rfl) ha
    simpa only [Rat.smul_def,mul_one] using (supplied L D).smul_mem a hm
  have hv : (b : ℝ) * Real.sqrt 3 ∈ supplied L D := by
    by_cases hb : b = 0
    · rw [hb,Rat.cast_zero,zero_mul]
      exact Submodule.zero_mem _
    have ha : parentRadix i = .threeHalves → Axis.surd = .unit := by
      intro ec
      have short := (parent_scale hp).2.2 ec
      rw [ec] at g
      exact (hb (short_no_surd baker g short)).elim
    have hm : Real.sqrt 3 ∈ supplied L D := g.direction baker .surd ha hb
    simpa only [Rat.smul_def] using (supplied L D).smul_mem b hm
  exact (supplied L D).add_mem hu hv

theorem six_local_old (baker : BakerIndependence) (red : ParentReduction)
    (i : Row) : old W i.N i.B = inherited i := by
  have mono := fun (L : ℕ) (D : ℚ) (N : ℕ) (B : ℚ) (hl : 0 < L) (_ : 1 < |D|)
      (h : BBP.Transform.Lifts L D N B) => W_mono hl h
  have mono' := fun (L : ℕ) (D : ℚ) (N : ℕ) (B : ℚ) (_ : 0 < L) (_ : 1 < |D|)
      (h : BBP.Transform.Lifts L D N B) => supplied_mono h
  rw [← old_at_row supplied (fun _ _ _ _ => rfl) i,
    old_eq_parentSpace W mono i, old_eq_parentSpace supplied mono' i]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨L,D,hp,hx⟩
    exact ⟨L,D,hp,parent_inclusion baker red hp hx⟩
  · apply Submodule.span_mono
    rintro x ⟨L,D,hp,hx⟩
    exact ⟨L,D,hp,supplied_le_W L D hx⟩

theorem six_local_primitive (baker : BakerIndependence) (red : ParentReduction)
    (i : Row) : Primitive W i.N i.B := by
  intro he
  have h := row_mem_W i
  rw [he, six_local_old baker red i] at h
  exact value_not_inherited i h

#print axioms parent_scale
#print axioms restrict_parents
#print axioms short_no_surd
#print axioms parent_inclusion
#print axioms six_local_old
#print axioms six_local_primitive
end BBP.Plane
end

-- LogGrid.lean
/-!
# The uncontracted logarithmic grid

Every admissible fixed rational vector gives one rational polynomial
on all reciprocal endpoints, for both signs and every positive length.
The converse here recovers the same vector with its original signed base.
No restriction on active phases is used.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform

def rawPoly (N : ℕ) (A : ℕ → ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Icc 1 N, Polynomial.C (-(A r / (N : ℚ))) * Polynomial.X ^ r

def rawWeight (N : ℕ) (A : ℕ → ℚ) (x : ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 N, (-(A r / (N : ℚ)) : ℚ) * (x⁻¹)^r

theorem raw_eval (N : ℕ) (A : ℕ → ℚ) (x : ℂ) :
    Polynomial.aeval x⁻¹ (rawPoly N A) = rawWeight N A x := by
  simp [rawPoly,rawWeight]

variable {N : ℕ} {B : ℚ} {z t : ℂ}

theorem grid_inside (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B : ℂ)⁻¹) :
    t ≠ 0 ∧ ∀ j : ℕ, ‖t * z^j‖ < 1 := by
  have hb : 1 < |(B : ℝ)| := by exact_mod_cast hB
  have hn : (B : ℂ) ≠ 0 := by
    have h : B ≠ 0 := by intro e; rw [e, abs_zero] at hB; norm_num at hB
    exact_mod_cast h
  constructor
  · intro e
    rw [e, zero_pow hN.ne'] at ht
    exact inv_ne_zero hn ht.symm
  · intro j
    rw [norm_mul,norm_pow,hz.norm'_eq_one hN.ne',one_pow,mul_one]
    apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp
    rw [← norm_pow,ht,norm_inv,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ hb

theorem raw_hasSum (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B : ℂ)⁻¹) (A : ℕ → ℚ) :
    HasSum (fun n => (term 1 B N A n : ℂ))
      (∑ j : Fin N, rawWeight N A (t * z^j.val) * Complex.log (1 - t * z^j.val)) := by
  obtain ⟨h0,hi⟩ := grid_inside hN hB hz ht
  have e := BBP.Analytic.bbpSeries hN hz hi h0 (fun r => (A r : ℂ))
  rw [ht] at e
  rw [Fin.sum_univ_eq_sum_range (fun j => rawWeight N A (t * z^j) * Complex.log (1 - t * z^j)) N]
  simp only [rawWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  convert e using 1
  · funext n
    simp [term]
  · refine Finset.sum_congr rfl ?_
    intro r _
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [inv_pow, mul_pow, ← pow_mul, Nat.mul_comm j r, pow_mul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem raw_log_iff (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B : ℂ)⁻¹) (A : ℕ → ℚ) (a b : ℚ) :
    HasSum (term 1 B N A) (realValue a b * Real.pi) ↔
    (∑ j : Fin N, rawWeight N A (t * z^j.val) * Complex.log (1 - t * z^j.val)) =
      target a b * (Real.pi * Complex.I) := by
  have htarg : target a b * (Real.pi * Complex.I) =
      ((realValue a b * Real.pi : ℝ) : ℂ) := by
    unfold target realValue
    push_cast
    linear_combination -((a : ℂ) + (b : ℂ) * (Real.sqrt 3 : ℂ)) * Real.pi * Complex.I_sq
  rw [htarg, ← Complex.hasSum_ofReal]
  have hs := raw_hasSum hN hB hz ht A
  exact ⟨fun h => hs.unique h,fun h => h ▸ hs⟩

theorem raw_grid_exists (hN : 0 < N) (hB : 1 < |B|) {a b : ℚ}
    (hx : realValue a b ∈ W N B) :
    ∃ (z t : ℂ) (P : Polynomial ℚ), IsPrimitiveRoot z N ∧ t^N = (B : ℂ)⁻¹ ∧
      (∑ j : Fin N, Polynomial.aeval (t * z^j.val)⁻¹ P * Complex.log (1 - t * z^j.val)) =
      target a b * (Real.pi * Complex.I) := by
  obtain ⟨_,A,ha⟩ := mem_W.mp hx
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B : ℂ)⁻¹ hN
  have hz := Complex.isPrimitiveRoot_exp N hN.ne'
  refine ⟨_,t,rawPoly N A,hz,ht,?_⟩
  simp only [raw_eval]
  exact (raw_log_iff hN hB hz ht A a b).mp ha

private theorem grid_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) :=
  ⟨Polynomial.X - Polynomial.C q, (Polynomial.monic_X_sub_C q).ne_zero, by simp⟩

private theorem grid_target (a b : ℚ) : target a b ∈ algebraicField := by
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hs : IsAlgebraic ℚ (Real.sqrt 3 : ℂ) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    simpa using grid_rat 3
  exact ((grid_rat a).add ((grid_rat b).mul hs)).neg.mul hi

/-- An arbitrary rational-linear operation acts only on the weights. -/
theorem raw_transport (baker : BakerIndependence)
    (hN : 0 < N) (hB : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B : ℂ)⁻¹) {A : ℕ → ℚ} {a b : ℚ}
    (he : HasSum (term 1 B N A) (realValue a b * Real.pi)) (F : ℂ →ₗ[ℚ] ℂ) :
    (∑ j : Fin N, F (rawWeight N A (t * z^j.val)) * Complex.log (1 - t * z^j.val)) =
    F (target a b) * (Real.pi * Complex.I) := by
  have halg (j : ℕ) : IsAlgebraic ℚ (t * z^j) := by
    apply IsAlgebraic.of_pow hN
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,mul_one,ht]
    exact (grid_rat B).inv
  have hw (j : ℕ) : rawWeight N A (t * z^j) ∈ algebraicField := by
    apply Subfield.sum_mem
    intro r _
    exact (grid_rat _).mul ((halg j).inv.pow _)
  have hn (j : Fin N) : 1 - t * z^j.val ≠ 0 := by
    have hi := (grid_inside hN hB hz ht).2 j.val
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hi
    exact (lt_irrefl _ hi)
  let incl : algebraicField →ₗ[ℚ] ℂ :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by intro q x; simp [Algebra.smul_def] }
  exact transport_pi (K := algebraicField) baker (fun x => x.property)
    (fun j : Fin N => 1 - t * z^j.val) hn (fun j => isAlgebraic_one.sub (halg _))
    (fun j => ⟨_,hw j.val⟩) ⟨_,grid_target a b⟩ (F.comp incl)
    ((raw_log_iff hN hB hz ht A a b).mp he)

#print axioms raw_eval
#print axioms grid_inside
#print axioms raw_hasSum
#print axioms raw_log_iff
#print axioms raw_grid_exists
#print axioms raw_transport
end BBP.Plane
end

-- GaussianLocal.lean
/-!
# The two Gaussian parents of L5

All weights at lengths four and bases −4 and −64 lie in the Gaussian
field. A cyclotomic automorphism fixing i and negating √3 therefore
eliminates the surd component. This argument needs no phase support table.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates

theorem fixed_raw_target (baker : BakerIndependence)
    {N : ℕ} {B a b : ℚ} {z t : ℂ} (hN : 0 < N) (hB : 1 < |B|)
    (hz : IsPrimitiveRoot z N) (ht : t^N = (B : ℂ)⁻¹)
    (hx : realValue a b ∈ W N B)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : σ z = z) (hu : σ t = t) :
    σ (target a b) = target a b := by
  obtain ⟨_,A,hA⟩ := mem_W.mp hx
  have h := raw_transport baker hN hB hz ht hA σ.toLinearMap
  have eq (j : ℕ) : σ.toLinearMap (rawWeight N A (t * z^j)) =
      rawWeight N A (t * z^j) := by
    change σ _ = _
    simp only [rawWeight,map_sum,map_mul,map_ratCast,map_pow,map_inv₀,hs,hu]
  simp only [eq] at h
  have e := h.symm.trans ((raw_log_iff hN hB hz ht A a b).mp hA)
  exact mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) e

theorem gaussian_parent (baker : BakerIndependence) {D : ℚ} (hd : D = -4 ∨ D = -64) :
    W 4 D ≤ Submodule.span ℚ ({1} : Set ℝ) := by
  intro x hx
  obtain ⟨a,b,hx'⟩ := (mem_W.mp hx).1
  change x = realValue a b at hx'
  subst x
  have hp : IsPrimitiveRoot standardRoot 120 := by
    simpa [standardRoot] using Complex.isPrimitiveRoot_exp 120 (by decide)
  obtain ⟨σ,_,hi,_,hs⟩ := action120 hp 41 (by decide)
  norm_num [neg120 hp] at hi hs
  have ht : ∃ t : ℂ, t^4 = (D : ℂ)⁻¹ ∧ σ t = t := by
    rcases hd with rfl|rfl
    · refine ⟨(1 + Complex.I)/2,?_,by simp [hi,map_ofNat]⟩
      push_cast
      rw [show (4 : ℕ) = 2*2 from rfl, pow_mul,
          show ((1 + Complex.I)/2)^2 = Complex.I/2 by linear_combination Complex.I_sq / 4]
      norm_num [div_pow,Complex.I_sq]
    · refine ⟨(1 + Complex.I)/4,?_,by simp [hi,map_ofNat]⟩
      push_cast
      rw [show (4 : ℕ) = 2*2 from rfl, pow_mul,
          show ((1 + Complex.I)/4)^2 = Complex.I/8 by linear_combination Complex.I_sq / 16]
      norm_num [div_pow,Complex.I_sq]
  obtain ⟨t,hp4,ht⟩ := ht
  have hB : 1 < |D| := by rcases hd with rfl|rfl <;> norm_num
  have h := fixed_raw_target baker (by decide : 0 < 4) hB Complex.isPrimitiveRoot_I hp4 hx σ hi ht
  simp only [target,map_mul,map_neg,map_add,map_ratCast,hs,hi] at h
  have h0 : (2 : ℂ) * (b : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I = 0 := by
    linear_combination h
  have hb : (b : ℂ) = 0 := by
    have hn : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero)).resolve_right hn)).resolve_left
      (by norm_num)
  have hq : b = 0 := by exact_mod_cast hb
  exact Submodule.mem_span_singleton.mpr ⟨a, by simp [realValue,hq,Rat.smul_def]⟩

theorem W_at_L3 (baker : BakerIndependence) :
    W 4 (-4) = Submodule.span ℚ ({1} : Set ℝ) := by
  apply le_antisymm (gaussian_parent baker (Or.inl rfl))
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (row_mem_W .L3))

theorem primitive_L5_iff (baker : BakerIndependence) :
    Primitive W 12 (-64) ↔ W 6 (-64) ≤ Submodule.span ℚ ({1} : Set ℝ) := by
  constructor
  · intro h x hx
    obtain ⟨a,b,e⟩ := (mem_W.mp hx).1
    subst x
    by_cases hb : b = 0
    · exact Submodule.mem_span_singleton.mpr ⟨a, by simp [hb,Rat.smul_def]⟩
    have mono := fun (L : ℕ) (D : ℚ) (N : ℕ) (B : ℚ) (hl : 0 < L) (_ : 1 < |D|)
        (lift : BBP.Transform.Lifts L D N B) => W_mono hl lift
    have sub (L : ℕ) (D : ℚ) (hp : (L,D) ∈ parents .L5) : W L D ≤ old W 12 (-64) :=
      (old_le_iff_parent_tests W mono .L5 (old W 12 (-64))).mp le_rfl L D hp
    have hu : (1 : ℝ) ∈ old W 12 (-64) := sub 4 (-4) (by decide) (row_mem_W .L3)
    have hv : Real.sqrt 3 ∈ old W 12 (-64) := by
      have hs := (old W 12 (-64)).sub_mem (sub 6 (-64) (by decide) hx)
        ((old W 12 (-64)).smul_mem a hu)
      have hq := (old W 12 (-64)).smul_mem b⁻¹ hs
      have hn : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      simpa [Rat.smul_def,inv_mul_cancel_left₀ hn] using hq
    apply False.elim
    apply h
    apply le_antisymm _ (old_le_W _ _)
    rintro y hy
    obtain ⟨c,d,rfl⟩ := (mem_W.mp hy).1
    simpa only [Rat.smul_def,mul_one] using (old W 12 (-64)).add_mem
      ((old W 12 (-64)).smul_mem c hu) ((old W 12 (-64)).smul_mem d hv)
  · intro h
    apply primitive_of_parent_tests W (fun _ _ _ _ hl _ lift => W_mono hl lift) .L5 (row_mem_W .L5)
    intro L D hp
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact gaussian_parent baker (Or.inr rfl)
    · exact gaussian_parent baker (Or.inl rfl)

#print axioms fixed_raw_target
#print axioms gaussian_parent
#print axioms W_at_L3
#print axioms primitive_L5_iff
end BBP.Plane
end

-- PairTest.lean
/-!
# A rational trace test for conjugate logarithms

If a rational coordinate of the target survives and the only contributing
arguments form one conjugate pair, the quotient of the arguments is a root
of unity. A nonintegral rational trace excludes this possibility.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

theorem trace_integral {v : ℂ} (q : ℚ) (hv : v = Complex.exp ((q : ℂ) *
    (Real.pi * Complex.I))) {s : ℚ} (hs : v + v⁻¹ = (s : ℂ)) : s.den = 1 := by
  have hp : 0 < q.den := q.den_pos
  have hp' : (q.den : ℂ) ≠ 0 := by positivity
  have he : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
    have h := congrArg (fun r : ℚ => (r : ℂ)) q.num_div_den
    push_cast at h
    exact (mul_comm _ _).trans ((div_eq_iff hp').mp h).symm
  have hpow : v^(q.den * 2) = 1 := by
    rw [hv,pow_mul,← Complex.exp_natCast_mul,← mul_assoc,he,Complex.exp_intCast_mul,
      Complex.exp_pi_mul_I,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
  have hi : IsIntegral ℤ v :=
    IsIntegral.of_pow (Nat.mul_pos hp (by decide : 0 < 2)) (hpow.symm ▸ isIntegral_one)
  have hj : IsIntegral ℤ v⁻¹ := by
    apply IsIntegral.of_pow (Nat.mul_pos hp (by decide : 0 < 2))
    rw [inv_pow,hpow,inv_one]
    exact isIntegral_one
  have hr : IsIntegral ℤ s := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    change IsIntegral ℤ (s : ℂ)
    rw [← hs]
    exact hi.add hj
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  rw [← hm]
  simp

theorem trace_obstruction {u v : ℂ} {s : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : u/v + v/u = (s : ℂ)) (hd : s.den ≠ 1)
    {q y : ℚ} (hy : y ≠ 0)
    (h : (q : ℂ) * (Complex.log u - Complex.log v) =
      (y : ℂ) * (Real.pi * Complex.I)) : False := by
  have hq : (q : ℂ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    exact (mul_ne_zero (by exact_mod_cast hy) (mul_ne_zero
      (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)) h.symm
  have he : Complex.log u - Complex.log v = ((y/q : ℚ) : ℂ) * (Real.pi * Complex.I) := by
    rw [Rat.cast_div,div_mul_eq_mul_div,eq_div_iff hq,mul_comm]
    exact h
  apply hd
  refine trace_integral (v := u/v) (y/q) ?_ (by rwa [inv_div])
  rw [← he,Complex.exp_sub,Complex.exp_log hu,Complex.exp_log hv]

def QCoord (F : ℂ →ₗ[ℚ] ℚ) : ℂ →ₗ[ℚ] ℂ := (Algebra.linearMap ℚ ℂ).comp F

theorem imaginary_test {a b : ℚ} (h : realValue a b ≠ 0) :
    ∃ F : ℂ →ₗ[ℚ] ℚ, F (target a b) ≠ 0 ∧ ∀ x : ℂ, F (conj x) = -F x := by
  let basis := Module.Basis.ofVectorSpace ℚ ℝ
  have hn : ∃ i, basis.coord i (realValue a b) ≠ 0 := by
    by_contra! hs
    apply h
    apply basis.repr.injective
    rw [map_zero]
    ext i
    exact hs i
  obtain ⟨i,hi⟩ := hn
  refine ⟨(basis.coord i).comp (Complex.imCLM.toLinearMap.restrictScalars ℚ),?_,?_⟩
  · change basis.coord i (target a b).im ≠ 0
    have e : (target a b).im = -(realValue a b) := by
      simp [target,realValue,Complex.mul_im]
    rwa [e,map_neg,neg_ne_zero]
  · intro x
    change basis.coord i (conj x).im = -basis.coord i x.im
    rw [Complex.conj_im,map_neg]

theorem raw_conj (N : ℕ) (A : ℕ → ℚ) (x : ℂ) :
    rawWeight N A (conj x) = conj (rawWeight N A x) := by
  simp only [rawWeight,map_sum,map_mul,map_ratCast,map_pow,map_inv₀]

theorem pair_grid_two (baker : BakerIndependence)
    {B : ℚ} (hB : 1 < |B|) {t : ℂ} (ht : t^2 = (B : ℂ)⁻¹)
    (hc : conj t = -t) {s : ℚ}
    (tr : (1-t)/(1+t) + (1+t)/(1-t) = (s : ℂ)) (hd : s.den ≠ 1) :
    W 2 B = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨⟨a,b,e⟩,A,hA⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  by_contra hn
  obtain ⟨F,hy,hf⟩ := imaginary_test hn
  have hz : IsPrimitiveRoot (-1 : ℂ) 2 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by norm_num)
    intro n hp hl
    rw [show n = 1 by omega]
    norm_num
  have e := raw_transport baker (by decide : 0 < 2) hB hz ht hA (QCoord F)
  have hnt (j : ℕ) : 1 - t * (-1 : ℂ)^j ≠ 0 := by
    have hi := (grid_inside (by decide) hB hz ht).2 j
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hi
    exact (lt_irrefl _ hi)
  have hc' : F (rawWeight 2 A (-t)) = -F (rawWeight 2 A t) := by
    rw [← hc,raw_conj,hf]
  apply trace_obstruction (by simpa using hnt 0) (by simpa using hnt 1) tr hd
    (q := F (rawWeight 2 A t)) hy
  simp [Fin.sum_univ_two,QCoord,hc',mul_add,sub_eq_add_neg] at e ⊢
  exact e

theorem quadratic_parent (baker : BakerIndependence)
    {B : ℚ} (hB : 1 < |B|) (hneg : B < 0) {s : ℚ}
    (hs : 2 * (B + 1) = s * (B - 1)) (hd : s.den ≠ 1) :
    W 2 B = ⊥ := by
  let t : ℂ := (Real.sqrt (-(B : ℝ)⁻¹) : ℂ) * Complex.I
  have ht : t^2 = (B : ℂ)⁻¹ := by
    have hn : (B : ℝ) < 0 := by exact_mod_cast hneg
    unfold t
    rw [mul_pow,Complex.I_sq, ← Complex.ofReal_pow,Real.sq_sqrt (neg_nonneg.mpr (inv_nonpos.mpr hn.le))]
    push_cast
    ring
  refine pair_grid_two baker hB ht (by simp [t]) ?_ hd
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hneg.ne
  have h0 : 1 - t^2 ≠ 0 := by
    rw [ht, sub_ne_zero]
    intro he
    have he' : (B : ℂ) = 1 := by simpa using congrArg Inv.inv he.symm
    have : B = 1 := by exact_mod_cast he'
    linarith
  have h1 : (1-t)*(1+t) ≠ 0 := by convert h0 using 2; ring
  have e : 2 * ((B : ℂ)+1) = (s : ℂ) * ((B : ℂ)-1) := by exact_mod_cast hs
  rw [div_add_div _ _ (mul_ne_zero_iff.mp h1).2 (mul_ne_zero_iff.mp h1).1]
  apply (div_eq_iff (by rwa [mul_comm])).mpr
  have ht' : (B : ℂ) * t^2 = 1 := by rw [ht,mul_inv_cancel₀ hb]
  apply mul_left_cancel₀ hb
  linear_combination e + (2 + (s : ℂ)) * ht'

theorem three_quadratic_parents (baker : BakerIndependence) :
    W 2 (-4) = ⊥ ∧ W 2 (-64/27) = ⊥ ∧ W 2 (-4/3) = ⊥ :=
  ⟨quadratic_parent baker (by norm_num) (by norm_num) (s := 6/5) (by norm_num) (by decide +kernel),
   quadratic_parent baker (by norm_num) (by norm_num) (s := 74/91) (by norm_num) (by decide +kernel),
   quadratic_parent baker (by norm_num) (by norm_num) (s := 2/7) (by norm_num) (by decide +kernel)⟩

theorem primitive_L3 (baker : BakerIndependence) : Primitive W 4 (-4) := by
  apply primitive_of_parent_tests W (fun _ _ _ _ hl _ lift => W_mono hl lift) .L3 (row_mem_W .L3)
  intro L D hp
  simp [parents] at hp
  obtain ⟨rfl,rfl⟩ := hp
  rw [(three_quadratic_parents baker).1]
  exact bot_le

#print axioms trace_integral
#print axioms trace_obstruction
#print axioms imaginary_test
#print axioms raw_conj
#print axioms pair_grid_two
#print axioms quadratic_parent
#print axioms three_quadratic_parents
#print axioms primitive_L3
end BBP.Plane
end

-- CubicParent.lean
/-!
# The cubic parent of L4

The real endpoint makes no contribution to an imaginary coordinate.
The other two endpoints have quotient trace −1/13.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

def rho : ℂ := (Real.sqrt 3 : ℂ) * Complex.I

theorem rho_sq : rho^2 = -3 := by
  rw [rho,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem rho_conj : conj rho = -rho := by simp [rho]

theorem cubic_parent (baker : BakerIndependence) : W 3 (-64/27) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨⟨a,b,e⟩,A,hA⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  by_contra hn
  obtain ⟨F,hy,hf⟩ := imaginary_test hn
  let z := (-1 + rho)/2
  let t : ℂ := -3/4
  have hz2 : z^2 = (-1-rho)/2 := by
    unfold z
    linear_combination rho_sq / 4
  have hz : IsPrimitiveRoot z 3 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide)
    · unfold z
      linear_combination ((rho - 3)/8) * rho_sq
    intro n hp hl
    have hr : rho ≠ 3 := by intro he; have h := rho_sq; rw [he] at h; norm_num at h
    have hl' : rho ≠ -3 := by intro he; have h := rho_sq; rw [he] at h; norm_num at h
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · rw [pow_one]
      intro h
      apply hr
      unfold z at h
      linear_combination 2*h
    · rw [hz2]
      intro h
      apply hl'
      linear_combination -2*h
  have ht : t^3 = ((-64/27 : ℚ) : ℂ)⁻¹ := by norm_num [t]
  have hB : 1 < |(-64/27 : ℚ)| := by norm_num
  have h := raw_transport baker (by decide : 0 < 3) hB hz ht hA (QCoord F)
  have h0 : F (rawWeight 3 A t) = 0 := by
    have h' := hf (rawWeight 3 A t)
    rw [← raw_conj, show conj t = t by norm_num [t,map_ofNat]] at h'
    linarith
  have h2 : F (rawWeight 3 A (t*z^2)) = -F (rawWeight 3 A (t*z)) := by
    have hc : conj (t*z) = t*z^2 := by
      rw [hz2]
      simp [t,z,rho_conj,map_ofNat,sub_eq_add_neg]
    rw [← hc,raw_conj,hf]
  let u := 1 - t*z
  let v := 1 - t*z^2
  have huv : u*v = 13/16 := by
    unfold u v
    rw [hz2]
    unfold t z
    linear_combination (-9/64)*rho_sq
  have hne : u ≠ 0 ∧ v ≠ 0 := mul_ne_zero_iff.mp (by rw [huv]; norm_num)
  have tr : u/v + v/u = ((-1/13 : ℚ) : ℂ) := by
    rw [div_add_div _ _ hne.2 hne.1,div_eq_iff (mul_ne_zero hne.2 hne.1)]
    unfold u v
    rw [hz2]
    unfold t z
    push_cast
    linear_combination (225/832)*rho_sq
  apply trace_obstruction hne.1 hne.2 tr (by decide +kernel) (q := F (rawWeight 3 A (t*z))) hy
  simp [Fin.sum_univ_succ,QCoord,h0,h2] at h
  unfold u v
  rw [mul_sub,sub_eq_add_neg]
  exact h

theorem primitive_L4 (baker : BakerIndependence) : Primitive W 6 (-64/27) := by
  apply primitive_of_parent_tests W (fun _ _ _ _ hl _ lift => W_mono hl lift) .L4 (row_mem_W .L4)
  intro L D hp
  simp [parents] at hp
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [cubic_parent baker]; exact bot_le
  · rw [(three_quadratic_parents baker).2.1]; exact bot_le
  · rw [(three_quadratic_parents baker).2.2]; exact bot_le

#print axioms rho_sq
#print axioms rho_conj
#print axioms cubic_parent
#print axioms primitive_L4
end BBP.Plane
end

-- Axes.lean
/-!
# Projection on two quadratic characters

Conjugate endpoints give differences of principal logarithms. The
automorphism fixing i and negating √3 interchanges two such pairs.
We transport the weights while keeping the principal logarithms fixed.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

def logPair (x : ℂ) := Complex.log (1-x) - Complex.log (1-conj x)
def piI : ℂ := Real.pi * Complex.I

theorem exp_logPair {x : ℂ} (h : 1 - x ≠ 0) :
    Complex.exp (logPair x) = (1-x)/(1-conj x) := by
  have h' : 1-conj x ≠ 0 := by
    intro e
    exact h (by simpa using congrArg (conj : ℂ → ℂ) e)
  rw [logPair,Complex.exp_sub,Complex.exp_log h,Complex.exp_log h']

theorem logPair_obstruction {E : ℂ} {s : ℚ}
    (ht : Complex.exp E + (Complex.exp E)⁻¹ = (s : ℂ)) (hd : s.den ≠ 1)
    {q y : ℚ} (hy : y ≠ 0)
    (h : (q : ℂ)*E = (y : ℂ)*piI) : False := by
  have hq : (q : ℂ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    exact (mul_ne_zero (by exact_mod_cast hy) (mul_ne_zero
      (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)) h.symm
  have he : E = ((y/q : ℚ) : ℂ)*piI := by
    rw [Rat.cast_div,div_mul_eq_mul_div,eq_div_iff hq,mul_comm]
    exact h
  exact hd (trace_integral (y/q) (congrArg Complex.exp he) ht)

theorem twoPair_trace {x y : ℂ} {s : ℚ} (h : (1-x)*(1-y) ≠ 0)
    (tr : ((1-x)*(1-y))^2 + (conj ((1-x)*(1-y)))^2 =
      (s : ℂ)*((1-x)*(1-y))*(conj ((1-x)*(1-y)))) :
    Complex.exp (logPair x + logPair y) + (Complex.exp (logPair x + logPair y))⁻¹ =
      (s : ℂ) := by
  have h' : conj ((1-x)*(1-y)) ≠ 0 := by
    intro e
    exact h (by simpa using congrArg (conj : ℂ → ℂ) e)
  rw [Complex.exp_add,exp_logPair (mul_ne_zero_iff.mp h).1,
    exp_logPair (mul_ne_zero_iff.mp h).2,div_mul_div_comm,
    show (1-conj x)*(1-conj y) = conj ((1-x)*(1-y)) by simp,inv_div,
    div_add_div _ _ h' h,div_eq_iff (mul_ne_zero h' h)]
  linear_combination tr

theorem logPair_conj (x : ℂ) : logPair (conj x) = -logPair x := by
  simp [logPair]

def flipThree (σ : ℂ ≃ₐ[ℚ] ℂ) : Prop :=
  σ Complex.I = Complex.I ∧ σ (Real.sqrt 3 : ℂ) = -(Real.sqrt 3 : ℂ)

theorem flip_exists : ∃ σ, flipThree σ := by
  have hp : IsPrimitiveRoot standardRoot 120 := by
    simpa [standardRoot] using Complex.isPrimitiveRoot_exp 120 (by decide)
  obtain ⟨σ,_,hi,_,hs⟩ := action120 hp 41 (by decide)
  norm_num [neg120 hp] at hi hs
  exact ⟨σ,hi,hs⟩

def Imaginary (F : ℂ →ₗ[ℚ] ℚ) : Prop := ∀ x : ℂ, F (conj x) = -F x

theorem detect_surd {a b : ℚ} (hb : b ≠ 0) {σ} (hσ : flipThree σ) :
    ∃ F : ℂ →ₗ[ℚ] ℚ, Imaginary F ∧ F (target a b) - F (σ (target a b)) ≠ 0 := by
  obtain ⟨F,hn,hc⟩ := imaginary_test (a := 0) (b := 2*b)
    (by simp [realValue,hb,show Real.sqrt 3 ≠ 0 by positivity])
  refine ⟨F,hc,?_⟩
  rw [← map_sub,show target a b - σ (target a b) = target 0 (2*b) by
    simp [target,hσ.1,hσ.2]; ring]
  exact hn

theorem detect_unit {a b : ℚ} (ha : a ≠ 0) {σ} (hσ : flipThree σ) :
    ∃ F : ℂ →ₗ[ℚ] ℚ, Imaginary F ∧ F (target a b) + F (σ (target a b)) ≠ 0 := by
  obtain ⟨F,hn,hc⟩ := imaginary_test (a := 2*a) (b := 0) (by simp [realValue,ha])
  refine ⟨F,hc,?_⟩
  rw [← map_add,show target a b + σ (target a b) = target (2*a) 0 by
    simp [target,hσ.1,hσ.2]; ring]
  exact hn

def wt (N : ℕ) (A : ℕ → ℚ) (F : ℂ →ₗ[ℚ] ℚ) (x : ℂ) := F (rawWeight N A x)

theorem wt_conj {N A} {F : ℂ →ₗ[ℚ] ℚ} (hf : Imaginary F) (x : ℂ) :
    wt N A F (conj x) = -wt N A F x := by
  rw [wt,raw_conj,hf,wt]

theorem transported (baker : BakerIndependence) {N : ℕ} {B a b : ℚ} {z t : ℂ}
    (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N) (ht : t^N = (B : ℂ)⁻¹)
    {A : ℕ → ℚ} (ha : HasSum (term 1 B N A) (realValue a b * Real.pi))
    (F : ℂ →ₗ[ℚ] ℚ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∑ j : Fin N, (wt N A F (σ (t*z^j.val)) : ℂ)*Complex.log (1-t*z^j.val)) =
      (F (σ (target a b)) : ℂ)*piI := by
  have h := raw_transport baker hn hb hz ht ha ((QCoord F).comp σ.toLinearMap)
  have e (x : ℂ) : σ (rawWeight N A x) = rawWeight N A (σ x) := by
    simp only [rawWeight,map_sum,map_mul,map_ratCast,map_pow,map_inv₀]
  simpa only [wt,piI,QCoord,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,
    Algebra.linearMap_apply,e,show ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) from fun q => rfl] using h

def sixthRoot : ℂ := (1+rho)/2

theorem sixth_root_powers :
    sixthRoot^2 = (-1+rho)/2 ∧ sixthRoot^3 = -1 ∧
    sixthRoot^4 = -sixthRoot ∧ sixthRoot^5 = -sixthRoot^2 := by
  have h2 : sixthRoot^2 = (-1+rho)/2 := by unfold sixthRoot; linear_combination rho_sq / 4
  have h3 : sixthRoot^3 = -1 := by unfold sixthRoot; linear_combination ((rho+3)/8)*rho_sq
  exact ⟨h2,h3,by rw [show 4 = 3+1 from rfl,pow_succ,h3,neg_one_mul],
    by rw [show 5 = 3+2 from rfl,pow_add,h3,neg_one_mul]⟩

theorem sixth_prim : IsPrimitiveRoot sixthRoot 6 := by
  obtain ⟨h2,h3,h4,h5⟩ := sixth_root_powers
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · rw [show 6 = 3*2 from rfl,pow_mul,h3]; norm_num
  intro l hl hu
  have h1 : sixthRoot ≠ 1 := by intro h; rw [h,one_pow] at h3; norm_num at h3
  have h1' : sixthRoot ≠ -1 := by
    intro e
    unfold sixthRoot at e
    have he : rho = -3 := by linear_combination 2*e
    have h := rho_sq
    rw [he] at h
    norm_num at h
  have he : sixthRoot^2 = sixthRoot-1 := by rw [h2]; unfold sixthRoot; ring
  interval_cases l
  · rwa [pow_one]
  · intro e
    have hx : sixthRoot = 2 := by linear_combination e - he
    rw [hx] at h3
    norm_num at h3
  · rw [h3]; norm_num
  · rw [h4]; intro e; exact h1' (neg_eq_iff_eq_neg.mp e)
  · intro e
    have hx : sixthRoot = 0 := by rw [h5] at e; linear_combination -e - he
    rw [hx] at h3
    norm_num at h3

def vx (r : ℚ) : ℂ := r * ((Real.sqrt 3 : ℂ) + Complex.I)
def vy (r : ℚ) : ℂ := r * (-(Real.sqrt 3 : ℂ) + Complex.I)
def vp (r : ℚ) : ℂ := 2 * (r : ℂ) * Complex.I

theorem sq3C : (Real.sqrt 3 : ℂ)^2 = 3 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num

theorem six_logs (baker : BakerIndependence) {B a b r : ℚ} (hb : 1 < |B|)
    (ht : vx r ^ 6 = (B : ℂ)⁻¹)
    {A : ℕ → ℚ} (ha : HasSum (term 1 B 6 A) (realValue a b * Real.pi))
    {F : ℂ →ₗ[ℚ] ℚ} (hf : Imaginary F)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : σ Complex.I = Complex.I)
    (h3 : σ (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) ∨ σ (Real.sqrt 3 : ℂ) = -(Real.sqrt 3 : ℂ)) :
    (wt 6 A F (σ (vx r)) : ℂ) * logPair (vx r) +
    (wt 6 A F (vp r) : ℂ) * logPair (vp r) +
    (wt 6 A F (σ (vy r)) : ℂ) * logPair (vy r) =
      (F (σ (target a b)) : ℂ) * piI := by
  have h := transported baker (by decide : 0 < 6) hb sixth_prim ht ha F σ
  have e1 : vx r * sixthRoot = vp r := by
    unfold vx sixthRoot rho vp
    linear_combination (r:ℂ)*Complex.I/2*sq3C + (r:ℂ)*(Real.sqrt 3:ℂ)/2*Complex.I_sq
  have e2 : vx r * sixthRoot^2 = vy r := by
    rw [sixth_root_powers.1]
    unfold vx vy rho
    linear_combination (r:ℂ)*Complex.I/2*sq3C + (r:ℂ)*(Real.sqrt 3:ℂ)/2*Complex.I_sq
  have e3 : vx r * sixthRoot^3 = conj (vy r) := by
    rw [sixth_root_powers.2.1]; simp [vx,vy]; ring
  have e4 : vx r * sixthRoot^4 = conj (vp r) := by
    rw [sixth_root_powers.2.2.1,mul_neg,e1]; simp [vp,map_ofNat]
  have e5 : vx r * sixthRoot^5 = conj (vx r) := by
    rw [sixth_root_powers.2.2.2,mul_neg,e2]; simp [vx,vy]; ring
  have hp : σ (vp r) = vp r := by simp [vp,hσ,map_ofNat]
  have cx : σ (conj (vx r)) = conj (σ (vx r)) := by
    rcases h3 with g|g <;> simp [vx,g,hσ]
  have cy : σ (conj (vy r)) = conj (σ (vy r)) := by
    rcases h3 with g|g <;> simp [vy,g,hσ]
  have cp : σ (conj (vp r)) = conj (vp r) := by simp [vp,hσ,map_ofNat]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,zero_add,pow_zero,pow_one,mul_one,
    e1,e2,e3,e4,e5,hp,cx,cy,cp,wt_conj hf,Rat.cast_neg] at h
  unfold logPair
  linear_combination h

#print axioms exp_logPair
#print axioms logPair_obstruction
#print axioms twoPair_trace
#print axioms detect_surd
#print axioms detect_unit
#print axioms transported
#print axioms sixth_prim
#print axioms six_logs
end BBP.Plane
end

-- FiveLocal.lean
/-!
# The last parent at −64 and the two quartic parents at radix 3/2
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

theorem vx_pow (r : ℚ) : vx r ^ 6 = -64*(r:ℂ)^6 := by
  have h : ((Real.sqrt 3 : ℂ) + Complex.I)^3 = 8*Complex.I := by
    linear_combination ((Real.sqrt 3 : ℂ) + 3*Complex.I)*sq3C +
      (3*(Real.sqrt 3 : ℂ)+Complex.I)*Complex.I_sq
  rw [vx,mul_pow, show 6 = 3*2 from rfl,pow_mul ((Real.sqrt 3 : ℂ)+Complex.I),h,
    mul_pow (8 : ℂ),Complex.I_sq]
  ring

theorem diff_trace :
    let E := logPair (vx (1/4)) - logPair (vy (1/4))
    Complex.exp E + (Complex.exp E)⁻¹ = ((23/13 : ℚ) : ℂ) := by
  have h : (1-vx (1/4))*(1-conj (vy (1/4))) = (7-rho)/8 := by
    simp [vx,vy,rho,map_ofNat]
    linear_combination -sq3C/16 - Complex.I_sq/16
  have hn : (1-vx (1/4))*(1-conj (vy (1/4))) ≠ 0 := by
    rw [h]
    intro e
    have he : rho = 7 := by linear_combination -8*e
    have h' := rho_sq
    rw [he] at h'
    norm_num at h'
  dsimp only
  rw [sub_eq_add_neg,← logPair_conj]
  apply twoPair_trace hn
  rw [h]
  simp only [map_div₀,map_sub,map_ofNat,rho_conj]
  push_cast
  linear_combination (49/832)*rho_sq

theorem last_parent_L5 (baker : BakerIndependence) :
    W 6 (-64) ≤ Submodule.span ℚ ({1} : Set ℝ) := by
  intro x hx
  obtain ⟨⟨a,b,e⟩,A,hA⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  by_cases h0 : b = 0
  · exact Submodule.mem_span_singleton.mpr ⟨a,by simp [realValue,h0,Rat.smul_def]⟩
  obtain ⟨σ,hσ⟩ := flip_exists
  obtain ⟨F,hf,hy⟩ := detect_surd (a := a) h0 hσ
  have ht : vx (1/4) ^ 6 = ((-64 : ℚ) : ℂ)⁻¹ := by rw [vx_pow]; norm_num
  have g := six_logs baker (by norm_num : 1 < |(-64 : ℚ)|) ht hA hf
  have h1 := g AlgEquiv.refl rfl (Or.inl rfl)
  have h2 := g σ hσ.1 (Or.inr hσ.2)
  have hx : σ (vx (1/4)) = vy (1/4) := by simp [vx,vy,hσ.1,hσ.2,map_ofNat]
  have hy' : σ (vy (1/4)) = vx (1/4) := by simp [vx,vy,hσ.1,hσ.2,map_ofNat]
  simp only [show ∀ w : ℂ, (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) w = w from fun _ => rfl] at h1
  rw [hx,hy'] at h2
  exfalso
  apply logPair_obstruction diff_trace (by decide +kernel)
    (q := wt 6 A F (vx (1/4)) - wt 6 A F (vy (1/4))) hy
  push_cast
  linear_combination h1 - h2

theorem primitive_L5 (baker : BakerIndependence) : Primitive W 12 (-64) :=
  (primitive_L5_iff baker).mpr (last_parent_L5 baker)

def quart (r : ℚ) : ℂ := (r : ℂ) * (Real.sqrt 3 : ℂ) * (1 + Complex.I)

theorem quart_sq (r : ℚ) : quart r ^ 2 = (6*(r:ℂ)^2)*Complex.I := by
  rw [quart,mul_pow,mul_pow,sq3C]
  linear_combination 3*(r:ℂ)^2*Complex.I_sq

theorem quart_pow (r : ℚ) : quart r ^ 4 = -36*(r:ℂ)^4 := by
  rw [show 4 = 2*2 from rfl,pow_mul,quart_sq,mul_pow,Complex.I_sq]
  ring

theorem four_logs (baker : BakerIndependence) {B a b r : ℚ} (hb : 1 < |B|)
    (ht : quart r ^ 4 = (B : ℂ)⁻¹)
    {A : ℕ → ℚ} (ha : HasSum (term 1 B 4 A) (realValue a b * Real.pi))
    {F : ℂ →ₗ[ℚ] ℚ} (hf : Imaginary F)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : σ Complex.I = Complex.I)
    (h3 : σ (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) ∨ σ (Real.sqrt 3 : ℂ) = -(Real.sqrt 3 : ℂ)) :
    (wt 4 A F (σ (quart r)) : ℂ) * logPair (quart r) +
    (wt 4 A F (σ (-quart r)) : ℂ) * logPair (-quart r) =
      (F (σ (target a b)) : ℂ) * piI := by
  have h := transported baker (by decide : 0 < 4) hb Complex.isPrimitiveRoot_I ht ha F σ
  have e1 : quart r * Complex.I = conj (-quart r) := by
    simp [quart]
    linear_combination (r:ℂ)*(Real.sqrt 3:ℂ)*Complex.I_sq
  have e2 : quart r * Complex.I^2 = -quart r := by rw [Complex.I_sq,mul_neg_one]
  have e3 : quart r * Complex.I^3 = conj (quart r) := by
    rw [pow_succ, ← mul_assoc,e2,neg_mul,e1,map_neg,neg_neg]
  have cx : σ (conj (quart r)) = conj (σ (quart r)) := by
    rcases h3 with g|g <;> simp [quart,g,hσ]
  have cy : σ (conj (-quart r)) = conj (σ (-quart r)) := by
    rw [map_neg,map_neg,cx,map_neg,map_neg]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,zero_add,pow_zero,pow_one,mul_one,
    e1,e2,e3,cx,cy,wt_conj hf,Rat.cast_neg] at h
  unfold logPair
  linear_combination h

theorem quart_parent (baker : BakerIndependence) {B r s : ℚ} (hb : 1 < |B|)
    (ht : -36*r^4 = B⁻¹)
    (hs : 2*(1-36*r^4) = s*(1+36*r^4)) (hd : s.den ≠ 1)
    {a b : ℚ} (hx : realValue a b ∈ W 4 B) : a = 0 := by
  by_contra ha
  obtain ⟨_,A,hA⟩ := mem_W.mp hx
  obtain ⟨σ,hσ⟩ := flip_exists
  obtain ⟨F,hf,hy⟩ := detect_unit (b := b) ha hσ
  have hp : quart r ^ 4 = (B : ℂ)⁻¹ := by rw [quart_pow]; exact_mod_cast ht
  have g := four_logs baker hb hp hA hf
  have h1 := g AlgEquiv.refl rfl (Or.inl rfl)
  have h2 := g σ hσ.1 (Or.inr hσ.2)
  have eq : σ (quart r) = -quart r := by simp [quart,hσ.1,hσ.2]
  simp only [show ∀ w : ℂ, (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) w = w from fun _ => rfl] at h1
  rw [map_neg,eq,neg_neg] at h2
  have h : (1-quart r)*(1- -quart r) = 1-6*(r:ℂ)^2*Complex.I := by
    linear_combination -quart_sq r
  have hn : (1-quart r)*(1- -quart r) ≠ 0 := by
    rw [h]
    intro e
    have he := congrArg (conj : ℂ → ℂ) e
    simp only [map_sub,map_one,map_mul,map_ofNat,map_pow,map_ratCast,Complex.conj_I,map_zero] at he
    apply one_ne_zero (α := ℂ)
    linear_combination (he + e)/2
  have he : 2*(1-36*(r:ℂ)^4) = (s:ℂ)*(1+36*(r:ℂ)^4) := by exact_mod_cast hs
  apply logPair_obstruction (twoPair_trace (s := s) hn ?_) hd
    (q := wt 4 A F (quart r) + wt 4 A F (-quart r)) hy
  · push_cast
    linear_combination h1 + h2
  · rw [h]
    simp only [map_sub,map_one,map_mul,map_ofNat,map_pow,map_ratCast,Complex.conj_I]
    linear_combination he + ((2+(s:ℂ))*36*(r:ℂ)^4)*Complex.I_sq

theorem quart_parents (baker : BakerIndependence) {a b : ℚ}
    (hx : realValue a b ∈ W 4 (-729/64) ∨ realValue a b ∈ W 4 (-9/4)) : a = 0 := by
  rcases hx with h|h
  · exact quart_parent baker (by norm_num) (r := 2/9) (s := 1330/793) (by norm_num)
      (by norm_num) (by decide +kernel) h
  · exact quart_parent baker (by norm_num) (r := 1/3) (s := 10/13) (by norm_num)
      (by norm_num) (by decide +kernel) h

#print axioms vx_pow
#print axioms diff_trace
#print axioms last_parent_L5
#print axioms primitive_L5
#print axioms quart_pow
#print axioms four_logs
#print axioms quart_parent
#print axioms quart_parents
end BBP.Plane
end

-- Separate.lean
/-!
# Separation of the primes 13 and 61

The ratio w has denominator 13 in both directions. A multiplicative
relation zⁿ = wᵐ (−1)ᵏ, with n positive, would make 13^|m| times each
of z and its inverse integral. Their sum has reduced denominator 61.
-/
noncomputable section
namespace BBP.Plane

private theorem scaled_pow {w : ℂ} (h : IsIntegral ℤ (13*w))
    (hi : IsIntegral ℤ (13*w⁻¹)) (m : ℤ) :
    IsIntegral ℤ ((13 : ℂ)^m.natAbs * w^m) := by
  rcases m.natAbs_eq with hm | hm
  · have he : w^m = w^m.natAbs := by exact (congrArg (fun k : ℤ => w^k) hm).trans (zpow_natCast _ _)
    rw [he,← mul_pow]
    exact h.pow _
  · have he : w^m = w⁻¹^m.natAbs := by
      calc
        _ = w^(-(m.natAbs:ℤ)) := congrArg (fun k : ℤ => w^k) hm
        _ = _ := by rw [zpow_neg,zpow_natCast,inv_pow]
    rw [he,← mul_pow]
    exact hi.pow _

private theorem scaled_root {z w : ℂ} {n : ℕ} (hn : 0 < n)
    (h : IsIntegral ℤ (13*w)) (hi : IsIntegral ℤ (13*w⁻¹))
    {m k : ℤ} (eq : z^n = w^m * (-1:ℂ)^k) :
    IsIntegral ℤ ((13 : ℂ)^m.natAbs * z) := by
  have hs : IsIntegral ℤ ((-1 : ℂ)^k) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
    exact isIntegral_one
  have ht : IsIntegral ℤ ((13 : ℂ)^m.natAbs) := by
    have hu : IsIntegral ℤ (13 : ℂ) := by simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) 13)
    exact hu.pow _
  apply IsIntegral.of_pow hn
  rw [mul_pow,eq]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  convert (ht.pow j).mul ((scaled_pow h hi m).mul hs) using 1
  ring

theorem separated {z w : ℂ} (hz : z + z⁻¹ = -22/61)
    (h : IsIntegral ℤ (13*w)) (hi : IsIntegral ℤ (13*w⁻¹))
    {n : ℕ} (hn : 0 < n) {m k : ℤ} (eq : z^n = w^m * (-1:ℂ)^k) : False := by
  have e : (z⁻¹)^n = (w⁻¹)^m * (-1:ℂ)^(-k) := by
    rw [inv_pow,eq,mul_inv,inv_zpow,zpow_neg]
  have h' : IsIntegral ℤ (13*(w⁻¹)⁻¹) := by simpa using h
  have hsum := (scaled_root hn h hi eq).add (scaled_root hn hi h' e)
  rw [← mul_add,hz] at hsum
  have hq : IsIntegral ℤ ((13:ℚ)^m.natAbs * (-22/61)) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    change IsIntegral ℤ (((13:ℚ)^m.natAbs * (-22/61) : ℚ) : ℂ)
    push_cast
    exact hsum
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  change (a : ℚ) = _ at ha
  rw [← mul_div_assoc,eq_div_iff (by norm_num)] at ha
  have he : a * 61 = (13:ℤ)^m.natAbs * (-22) := by exact_mod_cast ha
  have hp : Prime (61:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : (61:ℤ) ∣ 13^m.natAbs * (-22) := ⟨a,by rw [← he,mul_comm]⟩
  rcases hp.dvd_or_dvd hd with h₁|h₂
  · exact (by decide : ¬(61:ℤ) ∣ 13) (hp.dvd_of_dvd_pow h₁)
  · exact (by decide : ¬(61:ℤ) ∣ -22) h₂

private theorem clear_pair (x y : ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m k : ℤ, (n:ℂ)*x = m ∧ (n:ℂ)*y = k := by
  have e (q : ℚ) : (q.den : ℂ)*(q : ℂ) = (q.num : ℂ) := by
    have h := congrArg (fun r : ℚ => (r : ℂ)) q.num_div_den
    push_cast at h
    exact (mul_comm _ _).trans ((div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp h).symm
  refine ⟨x.den*y.den,Nat.mul_pos x.den_pos y.den_pos,y.den*x.num,x.den*y.num,?_,?_⟩
  · push_cast
    linear_combination (y.den:ℂ)*e x
  · push_cast
    linear_combination (x.den:ℂ)*e y

theorem pair_separation {E G : ℂ}
    (hz : Complex.exp E + (Complex.exp E)⁻¹ = -22/61)
    (hw : Complex.exp G + (Complex.exp G)⁻¹ = ((10/13:ℚ) : ℂ))
    (hi : IsIntegral ℤ (13*Complex.exp G))
    (hj : IsIntegral ℤ (13*(Complex.exp G)⁻¹))
    {q r y : ℚ} (hy : y ≠ 0)
    (h : (q:ℂ)*E + (r:ℂ)*G = (y:ℂ)*piI) : False := by
  by_cases hq : q = 0
  · subst q
    rw [Rat.cast_zero,zero_mul,zero_add] at h
    exact logPair_obstruction hw (by decide +kernel) hy h
  obtain ⟨n,hn,m,k,hm,hk⟩ := clear_pair (-r/q) (y/q)
  have he : E = ((-r/q : ℚ):ℂ)*G + ((y/q : ℚ):ℂ)*piI := by
    have hc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linear_combination h
  apply separated hz hi hj hn (m := m) (k := k)
  rw [← Complex.exp_natCast_mul,he,mul_add,← mul_assoc,hm,← mul_assoc,hk,
    Complex.exp_add,Complex.exp_intCast_mul,Complex.exp_intCast_mul,piI,Complex.exp_pi_mul_I]

#print axioms separated
#print axioms pair_separation
end BBP.Plane
end

-- AllSix.lean
/-!
# All six positive cases from Baker independence alone

For L6 only the rational direction must be new. It suffices that every
proper predecessor lies on the √3 line. The proof does not call the
global classification, a phase table, or a support hypothesis.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

def outerLog : ℂ := logPair (vx (1/3)) + logPair (vy (1/3))
def middleLog : ℂ := logPair (vp (1/3))

theorem outer_trace :
    Complex.exp outerLog + (Complex.exp outerLog)⁻¹ = -22/61 := by
  have h : (1-vx (1/3))*(1-vy (1/3)) = (5-6*Complex.I)/9 := by
    unfold vx vy
    push_cast
    linear_combination -sq3C/9 + Complex.I_sq/9
  have hn : (1-vx (1/3))*(1-vy (1/3)) ≠ 0 := by
    rw [h]
    intro he
    have e := congrArg Complex.re he
    norm_num [Complex.mul_re] at e
  rw [show (-22/61 : ℂ) = ((-22/61 : ℚ) : ℂ) by norm_num]
  apply twoPair_trace hn
  rw [h]
  simp only [map_div₀,map_sub,map_mul,map_ofNat,Complex.conj_I]
  push_cast
  linear_combination (400/549)*Complex.I_sq

theorem middle_ratios :
    13 * Complex.exp middleLog = 5-12*Complex.I ∧
    13 * (Complex.exp middleLog)⁻¹ = 5+12*Complex.I := by
  have h : 1-vp (1/3) ≠ 0 := by
    intro he
    have e := congrArg Complex.re he
    norm_num [vp,Complex.mul_re] at e
  have h' : 1-conj (vp (1/3)) ≠ 0 := by
    intro e
    exact h (by simpa using congrArg (conj : ℂ → ℂ) e)
  rw [middleLog,exp_logPair h,inv_div,← mul_div_assoc,div_eq_iff h',
    ← mul_div_assoc,div_eq_iff h]
  unfold vp
  simp only [map_mul,map_ofNat,map_ratCast,Complex.conj_I]
  push_cast
  constructor
  · linear_combination 8*Complex.I_sq
  · linear_combination 8*Complex.I_sq

theorem no_mixed_relation {q r y : ℚ} (hy : y ≠ 0)
    (h : (q:ℂ)*outerLog + (r:ℂ)*middleLog = (y:ℂ)*piI) : False := by
  obtain ⟨h1,h2⟩ := middle_ratios
  have h3 : Complex.exp middleLog + (Complex.exp middleLog)⁻¹ = ((10/13 : ℚ) : ℂ) := by
    push_cast
    linear_combination (h1+h2)/13
  have h5 : IsIntegral ℤ (5:ℂ) := by simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) 5)
  have h12 : IsIntegral ℤ (12:ℂ) := by simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) 12)
  have hi := h12.mul (Complex.isPrimitiveRoot_I.isIntegral (by decide))
  exact pair_separation outer_trace h3 (by rw [h1]; exact h5.sub hi)
    (by rw [h2]; exact h5.add hi) hy h

theorem last_parent_L6 (baker : BakerIndependence) {a b : ℚ}
    (hx : realValue a b ∈ W 6 (-729/64)) : a = 0 := by
  by_contra ha
  obtain ⟨_,A,hA⟩ := mem_W.mp hx
  obtain ⟨σ,hσ⟩ := flip_exists
  obtain ⟨F,hf,hy⟩ := detect_unit (b := b) ha hσ
  have ht : vx (1/3) ^ 6 = ((-729/64 : ℚ) : ℂ)⁻¹ := by rw [vx_pow]; norm_num
  have g := six_logs baker (by norm_num : 1 < |(-729/64 : ℚ)|) ht hA hf
  have h1 := g AlgEquiv.refl rfl (Or.inl rfl)
  have h2 := g σ hσ.1 (Or.inr hσ.2)
  have h3 : σ (vx (1/3)) = vy (1/3) := by simp [vx,vy,hσ.1,hσ.2,map_ofNat]
  have h4 : σ (vy (1/3)) = vx (1/3) := by simp [vx,vy,hσ.1,hσ.2,map_ofNat]
  simp only [show ∀ w : ℂ, (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) w = w from fun _ => rfl] at h1
  rw [h3,h4] at h2
  apply no_mixed_relation (q := wt 6 A F (vx (1/3)) + wt 6 A F (vy (1/3)))
    (r := 2*wt 6 A F (vp (1/3))) hy
  unfold outerLog middleLog
  push_cast
  linear_combination h1 + h2

theorem L6_old_le (baker : BakerIndependence) :
    old W 12 (-729/64) ≤ Submodule.span ℚ ({Real.sqrt 3} : Set ℝ) := by
  apply (old_le_iff_parent_tests W (fun _ _ _ _ hl _ h => W_mono hl h) .L6 _).mpr
  intro L D hp x hx
  obtain ⟨a,b,e⟩ := (mem_W.mp hx).1
  change x = realValue a b at e
  subst x
  have ha : a = 0 := by
    simp [parents] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact last_parent_L6 baker hx
    · exact quart_parents baker (Or.inl hx)
    · exact quart_parents baker (Or.inr hx)
  exact Submodule.mem_span_singleton.mpr ⟨b, by simp [realValue,ha,Rat.smul_def]⟩

theorem primitive_L6 (baker : BakerIndependence) : Primitive W 12 (-729/64) := by
  intro he
  have h : (1 : ℝ) ∈ W 12 (-729/64) := row_mem_W .L6
  rw [he] at h
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (L6_old_le baker h)
  rw [Rat.smul_def] at hq
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
  apply hi
  refine ⟨q⁻¹,?_⟩
  rw [Rat.cast_inv,inv_eq_of_mul_eq_one_right hq]

/-- Positive half of the six-type theorem on the actual infinite series.
The sole additional mathematical input is the independence form of
Baker's theorem. In particular the other-radix exclusion is not needed. -/
theorem all_six_primitive (baker : BakerIndependence) (i : Row) :
    Primitive W i.N i.B := by
  cases i
  · exact primitive_L1 baker
  · exact primitive_L2 baker
  · exact primitive_L3 baker
  · exact primitive_L4 baker
  · exact primitive_L5 baker
  · exact primitive_L6 baker

#print axioms outer_trace
#print axioms middle_ratios
#print axioms no_mixed_relation
#print axioms last_parent_L6
#print axioms L6_old_le
#print axioms primitive_L6
#print axioms all_six_primitive
end BBP.Plane
end

-- FiveDerive.lean
/-!
# Contracted Gaussian pairs by a rational trace obstruction

The two automorphisms in the direction test annihilate all weights
except the requested routes and, possibly, one Gaussian pair. If the
requested route is absent, project the surviving equation onto one
rational coordinate. The two Gaussian logarithms have the same nonzero
real part. Their coefficients must be opposite. The ratio of the
arguments then has a rational, nonintegral trace and cannot be a root
of unity. This proof uses no assertion about valuations above five.
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates

/-- Signed support data on the standard embedded grid. -/
structure CoreData (c : Radix) (N : ℕ) (B a b : ℚ) (r : ℕ) where
  d : ℕ
  l : ℕ
  e : ℕ
  pos : 0 < r
  mult : 0 < l
  length_eq : d * N = 2 * r * l
  sign_eq : B = (-1 : ℚ)^e * radix c ^ r
  shortened : realValue a b ∈ W (2*r) B
  K : Subfield ℂ
  alg : ∀ x : K, IsAlgebraic ℚ (x : ℂ)
  w : ℕ → K
  u : K
  target_eq : (u : ℂ) = target a b
  δ : Fin (M c) → ℂ
  nz : ∀ i, δ i ≠ 0
  algebraic : ∀ i, IsAlgebraic ℚ (δ i)
  logs : (∑ i : Fin (M c), (w i.val : ℂ) * Complex.log (δ i)) =
    (u : ℂ) * (Real.pi * Complex.I)
  support : ∀ i : Fin (M c), (w i.val : ℂ) ≠ 0 →
    ∃ j, FullCoset c d j ∧ d*j % M c = i.val ∧
      (standardRoot ^ ((120 / M c) * j)) ^ (2*r) = (-1 : ℂ)^e ∧
      δ i = 1 - (point standardRoot c d j)⁻¹ ∧
      (w i.val : ℂ) ∈ powersOf (point standardRoot c d j)

variable {c : Radix} {N r : ℕ} {B a b : ℚ}

theorem CoreData.primitive_root : IsPrimitiveRoot standardRoot 120 := by
  simpa [standardRoot] using Complex.isPrimitiveRoot_exp 120 (by decide)

def CoreData.nonDyadic (g : CoreData c N B a b r) (hne : c ≠ .two) :
    GridData c N B a b r :=
  ⟨g.d,g.l,g.e,g.pos,g.mult,g.length_eq,g.sign_eq,g.shortened,standardRoot,
    CoreData.primitive_root,g.K,g.alg,g.w,g.u,g.target_eq,g.δ,g.nz,g.algebraic,
    g.logs,g.support,fun h => (hne h).elim⟩

namespace Five

def plusArg (d : ℕ) : ℂ :=
  if d = 2 then ⟨1,1/2⟩ else if d = 3 then ⟨3/4,1/4⟩ else ⟨7/8,1/8⟩

def minusArg (d : ℕ) : ℂ :=
  if d = 2 then ⟨1,-1/2⟩ else if d = 3 then ⟨3/4,-1/4⟩ else ⟨7/8,-1/8⟩

private theorem contracted_point {d j : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5)
    (hr : d*j%120 ∈ row d) :
    point standardRoot .two d j = (coord d (d*j%120)).value := by
  have hpow : standardRoot ^ (d*j%120) = standardRoot ^ (d*j) := by
    rw [CoreData.primitive_root.eq_orderOf]
    exact pow_mod_orderOf _ _
  rw [point,show 120 / M .two * j * d = d*j by norm_num [M]; ring,
    ← hpow,coord_exact hd hr,radius,standardRoot,← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem gaussian_args {d j : ℕ} (hg : Gaussian c d j) :
    (d = 2 ∨ d = 3 ∨ d = 5) ∧
    (1 - (point standardRoot c d j)⁻¹ = plusArg d ∨
     1 - (point standardRoot c d j)⁻¹ = minusArg d) := by
  obtain ⟨rfl,hg⟩ := hg
  have hd : d = 2 ∨ d = 3 ∨ d = 5 := hg.imp And.left And.left
  have hr : d*j%120 ∈ row d := by
    rcases hg with ⟨rfl,h|h⟩ | ⟨rfl|rfl,h|h⟩ <;> rw [h] <;> decide +kernel
  refine ⟨hd,?_⟩
  rw [contracted_point hd hr]
  have inv (x y : ℂ) (he : x * (1-y) = 1) : 1 - x⁻¹ = y := by
    rw [inv_eq_of_mul_eq_one_right he,sub_sub_cancel]
  rcases hg with ⟨rfl,h|h⟩ | ⟨rfl|rfl,h|h⟩
  all_goals rw [h]
  · left; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,plusArg]
  · right; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,minusArg]
  · left; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,plusArg]
  · right; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,minusArg]
  · left; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,plusArg]
  · right; apply inv; apply Complex.ext <;> norm_num [coord,Point.value,minusArg]

private theorem conjugate_test {u v : ℂ} {s : ℚ} {m : ℝ}
    (hu : Complex.normSq u = m) (hv : Complex.normSq v = m)
    (h0 : m ≠ 0) (h1 : m ≠ 1)
    (tr : u*u + v*v = (s : ℂ)*(v*u)) (hd : s.den ≠ 1)
    {q t y : ℚ} (hy : y ≠ 0)
    (e : (q : ℂ) * Complex.log u + (t : ℂ) * Complex.log v =
      (y : ℂ) * (Real.pi * Complex.I)) : False := by
  have hnu : u ≠ 0 := by intro h; apply h0; rw [← hu,h,map_zero]
  have hnv : v ≠ 0 := by intro h; apply h0; rw [← hv,h,map_zero]
  have hn : ‖u‖ = ‖v‖ := by
    rw [← Complex.sq_norm] at hu hv
    nlinarith [norm_nonneg u,norm_nonneg v]
  have hl : Real.log ‖v‖ ≠ 0 := by
    intro h
    have he := Real.exp_log (norm_pos_iff.mpr hnv)
    rw [h,Real.exp_zero] at he
    apply h1
    rw [← hv,← Complex.sq_norm,← he,one_pow]
  have h := congrArg Complex.re e
  simp [Complex.mul_re,Complex.log_re,hn] at h
  have he : (q : ℝ) + (t : ℝ) = 0 := by
    apply (mul_eq_zero.mp (show ((q : ℝ) + (t : ℝ))*Real.log ‖v‖ = 0 by
      rw [add_mul]; exact h)).resolve_right hl
  have ht : t = -q := by
    have hj : q + t = 0 := by exact_mod_cast he
    linarith
  have htr : u/v + v/u = (s : ℂ) := by
    rw [div_add_div _ _ hnv hnu,div_eq_iff (mul_ne_zero hnv hnu)]
    linear_combination tr
  apply trace_obstruction hnu hnv htr hd (q := q) hy
  rw [ht,Rat.cast_neg,neg_mul] at e
  rw [mul_sub,sub_eq_add_neg]
  exact e

set_option maxHeartbeats 1200000 in
theorem no_pair {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5)
    {q t y : ℚ} (hy : y ≠ 0)
    (e : (q : ℂ)*Complex.log (plusArg d) + (t : ℂ)*Complex.log (minusArg d) =
      (y : ℂ) * (Real.pi * Complex.I)) : False := by
  rcases hd with rfl|rfl|rfl
  · refine conjugate_test (m := 5/4) (s := 6/5) ?_ ?_ (by norm_num) (by norm_num)
      ?_ (by decide +kernel) hy e
    · norm_num [plusArg,Complex.normSq_apply]
    · norm_num [minusArg,Complex.normSq_apply]
    · apply Complex.ext <;> norm_num [plusArg,minusArg,Complex.mul_re,Complex.mul_im]
  · refine conjugate_test (m := 5/8) (s := 8/5) ?_ ?_ (by norm_num) (by norm_num)
      ?_ (by decide +kernel) hy e
    · norm_num [plusArg,Complex.normSq_apply]
    · norm_num [minusArg,Complex.normSq_apply]
    · apply Complex.ext <;> norm_num [plusArg,minusArg,Complex.mul_re,Complex.mul_im]
  · refine conjugate_test (m := 25/32) (s := 48/25) ?_ ?_ (by norm_num) (by norm_num)
      ?_ (by decide +kernel) hy e
    · norm_num [plusArg,Complex.normSq_apply]
    · norm_num [minusArg,Complex.normSq_apply]
    · apply Complex.ext <;> norm_num [plusArg,minusArg,Complex.mul_re,Complex.mul_im]

theorem no_projected_sum {d : ℕ} {ι : Type} [Fintype ι]
    (δ : ι → ℂ) (w : ι → ℚ) {y : ℚ} (hy : y ≠ 0)
    (e : (∑ i, (w i : ℂ) * Complex.log (δ i)) = (y : ℂ) * (Real.pi * Complex.I))
    (active : ∀ i, w i ≠ 0 →
      (d = 2 ∨ d = 3 ∨ d = 5) ∧ (δ i = plusArg d ∨ δ i = minusArg d)) : False := by
  classical
  have hex : ∃ i, w i ≠ 0 := by
    by_contra! h
    simp only [h,Rat.cast_zero,zero_mul,Finset.sum_const_zero] at e
    exact (mul_ne_zero (by exact_mod_cast hy)
      (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)) e.symm
  obtain ⟨j,hj⟩ := hex
  let q (i : ι) := if δ i = plusArg d then w i else 0
  let t (i : ι) := w i - q i
  apply no_pair (active j hj).1 (q := ∑ i, q i) (t := ∑ i, t i) hy
  rw [← e,Rat.cast_sum,Rat.cast_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : δ i = plusArg d
  · simp [q,t,h]
  · by_cases h0 : w i = 0
    · simp [q,t,h0]
    · have hm := (active i h0).2.resolve_left h
      simp only [t,q,ite_eq_right h,sub_zero,Rat.cast_zero,zero_mul,zero_add]
      rw [hm]

end Five

theorem CoreData.direction (g : CoreData c N B a b r)
    (baker : BakerIndependence) (p : Axis) (ha : c = .threeHalves → p = .unit)
    (hne : component a b p ≠ 0) : p.value ∈ supplied N B := by
  have hz := CoreData.primitive_root
  obtain ⟨σ,hs⟩ := moves_exists hz (t := firstTest p) (by cases p <;> decide)
  obtain ⟨τ,ht⟩ := moves_exists hz (t := secondTest c p) (by cases c <;> cases p <;> decide)
  by_contra hnot
  let basis := Module.Basis.ofVectorSpace ℚ ℂ
  have hex : ∃ j, basis.coord j (difference σ τ (g.u : ℂ)) ≠ 0 := by
    by_contra! h
    apply hne
    apply detected hz hs ht
    rw [← g.target_eq]
    apply basis.repr.injective
    rw [map_zero]
    ext j
    exact h j
  obtain ⟨k,hk⟩ := hex
  let incl : g.K →ₗ[ℚ] ℂ :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by intro q x; simp [Algebra.smul_def] }
  let f := (basis.coord k).comp ((difference σ τ).comp incl)
  have he : (∑ i : Fin (M c), (f (g.w i.val) : ℂ)*Complex.log (g.δ i)) =
      (f g.u : ℂ)*(Real.pi*Complex.I) :=
    transport_pi baker g.alg g.δ g.nz g.algebraic (fun i : Fin (M c) => g.w i.val)
      g.u ((Algebra.linearMap ℚ ℂ).comp f) g.logs
  apply Five.no_projected_sum (d := g.d) g.δ (fun i => f (g.w i.val)) (y := f g.u) hk he
  intro i hi
  have hi' : (g.w i.val : ℂ) ≠ 0 := by
    intro h
    apply hi
    rw [show g.w i.val = 0 from Subtype.ext h,map_zero]
  obtain ⟨j,hj,_,hgrid,hδ,hpoly⟩ := g.support i hi'
  by_cases hg : Gaussian c g.d j
  · rw [hδ]
    exact Five.gaussian_args hg
  have hf : σ (point standardRoot c g.d j) = point standardRoot c g.d j ∨
      τ (point standardRoot c g.d j) = point standardRoot c g.d j := by
    by_cases h₁ : fixedPhase c g.d j (firstTest p) = true
    · exact Or.inl (hs.fixes hz h₁)
    by_cases h₂ : fixedPhase c g.d j (secondTest c p) = true
    · exact Or.inr (ht.fixes hz h₂)
    exact False.elim (hnot (routed_lift g.pos g.mult g.length_eq hj hz hgrid
      g.sign_eq (find_route ha hj hg h₁ h₂)))
  have hzero := LinearMap.mem_ker.mp
    ((difference_vanishes (commute_point hz hs ht _ _ _) hf) hpoly)
  exfalso
  apply hi
  change basis.coord k (difference σ τ (g.w i.val : ℂ)) = 0
  rw [hzero,map_zero]

/-- The two components of a mixed target are tested independently. The
restricted sector bound is used only for the surd component at 3/2. -/
theorem CoreData.supplied_value (g : CoreData c N B a b r)
    (baker : BakerIndependence) (bound : SectorBound) :
    realValue a b ∈ supplied N B := by
  have hu : (a : ℝ) ∈ supplied N B := by
    by_cases ha : a = 0
    · rw [ha,Rat.cast_zero]
      exact (supplied N B).zero_mem
    have hm : (1 : ℝ) ∈ supplied N B := g.direction baker .unit (fun _ => rfl) ha
    simpa only [Rat.smul_def, mul_one] using (supplied N B).smul_mem a hm
  have hv : (b : ℝ) * Real.sqrt 3 ∈ supplied N B := by
    by_cases hb : b = 0
    · rw [hb,Rat.cast_zero,zero_mul]
      exact (supplied N B).zero_mem
    have hnot : c = .threeHalves → Axis.surd = .unit := by
      intro hc
      subst c
      apply False.elim
      apply hb
      apply sector_rational (a := a) bound
      refine Submodule.subset_span ⟨r,g.pos,B,?_,g.shortened⟩
      rw [g.sign_eq,abs_mul,abs_pow,abs_pow]
      norm_num [radix]
    have hm : Real.sqrt 3 ∈ supplied N B := g.direction baker .surd hnot hb
    simpa only [Rat.smul_def] using (supplied N B).smul_mem b hm
  exact (supplied N B).add_mem hu hv

#print axioms CoreData.primitive_root
#print axioms Five.gaussian_args
#print axioms Five.no_pair
#print axioms Five.no_projected_sum
#print axioms CoreData.direction
#print axioms CoreData.supplied_value
end BBP.Plane
end

-- PositiveGrid.lean
/-!
# Reduction of signed orbits to ordinary positive grids

Dilation preserves each logarithmic weight on the fibre of the power map.
Packing preserves the weight at each old root. Squaring the base therefore
embeds either sign into the same positive support problem. The arithmetic
sieve on the positive grid remains an explicit input.
-/

noncomputable section
namespace BBP.Plane
open BBP.Transform

def PositivePhase : Prop :=
  ∀ (c : Radix) (m : ℕ) (A : ℕ → ℚ) (a b : ℚ),
    0 < m → realValue a b ≠ 0 →
    HasSum (term 1 (radix c ^ m) (2*m) A) (realValue a b * Real.pi) →
    ∀ x : ℂ, x^(2*m) = (radix c:ℂ)^m → rawWeight (2*m) A x⁻¹ ≠ 0 →
    ∃ j < M c, j ∈ phases c ∧ x = radius c * standardRoot ^ (120 / M c * j)

/-- Every point over the same contracted endpoint has the same weight. -/
theorem pad_weight {m : ℕ} (hm : 0 < m) (L : ℕ) (A : ℕ → ℚ) (x : ℂ) :
    rawWeight (m*L) (pad 1 m A) x⁻¹ = rawWeight L A (x^m)⁻¹ := by
  let I := (Finset.Icc 1 L).image (fun j => m * j)
  have hsub : I ⊆ Finset.Icc 1 (m * L) := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hr1, Nat.mul_le_mul_left m hr2⟩
  have hzero (j : ℕ) (hj : j ∈ Finset.Icc 1 (m * L)) (hji : j ∉ I) :
      (((-(pad 1 m A j / ((m*L : ℕ) : ℚ)) : ℚ) : ℂ) * x^j) = 0 := by
    have hn : ¬ m ∣ j := by
      rintro ⟨r,rfl⟩
      apply hji
      refine Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · by_contra h
        have hr : r = 0 := by omega
        simp [hr] at hj
      · exact Nat.le_of_mul_le_mul_left (Finset.mem_Icc.mp hj).2 hm
    simp [pad, hn]
  simp only [rawWeight,inv_inv]
  rw [← Finset.sum_subset hsub hzero]
  unfold I
  have hi : Set.InjOn (fun j => m * j) ↑(Finset.Icc 1 L) := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hm e
  rw [Finset.sum_image hi]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hn : (m : ℚ) ≠ 0 := by positivity
  rw [pad_at 1 hm A j,pow_one,Nat.cast_mul,mul_div_mul_left _ _ hn,pow_mul]

namespace PositiveGrid

private theorem tile_inj {k i j r t : ℕ} (hr : r < k) (ht : t < k)
    (h : k * i + r = k * j + t) : i = j ∧ r = t := by
  have he : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have ha := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at ha
      omega
    · exact heq
    · have ha := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at ha
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem tile_sum {L : ℕ} (hL : 0 < L) (k : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc 1 (k * L), f j =
      ∑ i ∈ Finset.range k, ∑ r ∈ Finset.Icc 1 L, f (L * i + r) := by
  let g : ℕ × ℕ → ℕ := fun p => L * p.1 + p.2
  let S := Finset.range k ×ˢ Finset.Icc 1 L
  have hi : Set.InjOn g ↑S := by
    intro a ha b hb hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp ha).2
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hb).2
    change L * a.1 + a.2 = L * b.1 + b.2 at hab
    obtain ⟨hp,hq⟩ := tile_inj (i := a.1) (j := b.1)
      (show a.2 - 1 < L by omega) (show b.2 - 1 < L by omega) (by omega)
    exact Prod.ext hp (by omega)
  have hs : S.image g = Finset.Icc 1 (k * L) := by
    ext j
    constructor
    · intro hj
      obtain ⟨⟨i,r⟩,h,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hi',hr⟩ := Finset.mem_product.mp h
      obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hr
      have hm := Nat.mul_le_mul_left L (Nat.succ_le_of_lt (Finset.mem_range.mp hi'))
      rw [Nat.mul_succ, Nat.mul_comm L k] at hm
      change L * i + L ≤ k * L at hm
      change 1 ≤ r at hr₁
      change r ≤ L at hr₂
      apply Finset.mem_Icc.mpr
      change 1 ≤ L * i + r ∧ L * i + r ≤ k * L
      omega
    · intro hj
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      have hq : (j - 1) / L < k := (Nat.div_lt_iff_lt_mul hL).2 (by omega)
      have hr := Nat.mod_lt (j - 1) hL
      have he := Nat.mod_add_div (j - 1) L
      refine Finset.mem_image.mpr ⟨((j - 1) / L, (j - 1) % L + 1),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq,Finset.mem_Icc.mpr ?_⟩,?_⟩
      · change 1 ≤ (j - 1) % L + 1 ∧ (j - 1) % L + 1 ≤ L
        omega
      · change L * ((j - 1) / L) + ((j - 1) % L + 1) = j
        omega
  rw [← hs, Finset.sum_image hi]
  unfold S
  rw [Finset.sum_product]

end PositiveGrid

/-- On an old endpoint the factor k from the sum over residue classes
cancels the factor 1/k in the normalized polynomial. -/
theorem pack_weight {L k : ℕ} {B : ℚ} (hL : 0 < L) (hk : 0 < k)
    (hb : B ≠ 0) (A : ℕ → ℚ) {x : ℂ} (hx : x^L = (B : ℂ)) :
    rawWeight (k*L) (pack B L A) x⁻¹ = rawWeight L A x⁻¹ := by
  simp only [rawWeight,inv_inv]
  rw [PositiveGrid.tile_sum hL k]
  have hB : (B:ℂ) ≠ 0 := by exact_mod_cast hb
  have hK : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnorm (v : ℂ) : v = ∑ _i ∈ Finset.range k, (k:ℂ)⁻¹ * v := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hK,one_mul]
  refine Eq.trans ?_ (hnorm _).symm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hi : (((B⁻¹)^i : ℚ) : ℂ) * (x^L)^i = 1 := by
    rw [hx,Rat.cast_pow,Rat.cast_inv,← mul_pow,inv_mul_cancel₀ hB,one_pow]
  rw [pack_at B L A i j hj,pow_add,pow_mul]
  push_cast at hi ⊢
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination -((k:ℂ)⁻¹ * (A j:ℂ) * (L:ℂ)⁻¹ * x^j) * hi

theorem signed_orbit (hs : PositivePhase) {c : Radix} {N d r : ℕ} {B a b : ℚ}
    {A : ℕ → ℚ} (_hn : 0 < N) (hr : 0 < r) (he : d*N = 2*r)
    (hb : |B| = radix c ^ r) (hx : realValue a b ≠ 0)
    (ha : HasSum (term 1 B N A) (realValue a b * Real.pi)) (x : ℂ)
    (hxB : x^(2*r) = (B:ℂ)) (hw : rawWeight N A (x^d)⁻¹ ≠ 0) :
    ∃ j < M c, j ∈ phases c ∧ x = radius c * standardRoot ^ (120 / M c * j) := by
  have hm : 0 < 2*r := Nat.mul_pos (by decide) hr
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  have hB : B ≠ 0 := by
    have hc : 0 < radix c := by cases c <;> norm_num [radix]
    apply abs_pos.mp
    rw [hb]
    exact pow_pos hc r
  have hBB : radix c ^ (2*r) = B^2 := by
    rw [Nat.mul_comm,pow_mul,← hb,sq_abs]
  let P := pad 1 d A
  have hp : HasSum (term 1 B (2*r) P) (realValue a b * Real.pi) := by
    rw [← he]
    exact (pad_iff 1 B N A hd _).mpr ha
  have hpack : HasSum (term 1 (radix c ^ (2*r)) (2*(2*r)) (pack B (2*r) P))
      (realValue a b * Real.pi) := by
    rw [hBB,funext (pack_term 1 B hm P 2)]
    exact group_hasSum (by decide : 0 < 2) hp
  apply hs c (2*r) (pack B (2*r) P) a b hm hx hpack x
  · rw [show 2*(2*r) = (2*r)*2 by ring,pow_mul,hxB,← Rat.cast_pow,← hBB,Rat.cast_pow]
  · rw [pack_weight hm (by decide : 0 < 2) hB P hxB,← he]
    unfold P
    rw [pad_weight hd N A x]
    exact hw

#print axioms pad_weight
#print axioms pack_weight
#print axioms signed_orbit
end BBP.Plane
end

-- Shorten.lean
/-!
# The gcd projection on a signed grid

Fix a real Nth root of c. A conjugacy rotating it by a primitive Nth
root gives, by commutation with complex conjugation, an automorphism
which fixes every root of unity and acts on the radical by the square
of a primitive root. Averaging its powers keeps precisely the offsets
divisible by N / gcd(N,2r). The weights move under Baker transport,
while the chosen branches of the logarithms stay fixed.
-/
noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform Polynomial
open scoped ComplexConjugate

def HasTwist (c : ℚ) (N : ℕ) : Prop :=
  ∃ (x : ℝ) (σ : ℂ ≃ₐ[ℚ] ℂ) (ζ : ℂ), (x:ℂ)^N = (c:ℂ) ∧
    IsPrimitiveRoot ζ N ∧ σ (x:ℂ) = ζ*(x:ℂ)

theorem twist_of_irreducible {c : ℚ} {N : ℕ} (hc : 0 < c) (hn : 0 < N)
    (hi : Irreducible (X^N - C c)) : HasTwist c N := by
  let x : ℝ := (c:ℝ) ^ ((N:ℝ)⁻¹)
  have hx : x^N = (c:ℝ) := by
    have hp : 0 < (c:ℝ) := by exact_mod_cast hc
    unfold x
    rw [← Real.rpow_mul_natCast hp.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hxc : (x:ℂ)^N = (c:ℂ) := by exact_mod_cast hx
  have hz := Complex.isPrimitiveRoot_exp N hn.ne'
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz' : ζ^N = 1 := hz.pow_eq_one
  obtain ⟨σ,hσ⟩ := BBP.Stage.roots_conjugate (x := (x:ℂ)) (y := ζ*(x:ℂ))
    (monic_X_pow_sub_C c hn.ne') hi (by simp [hxc]) (by simp [mul_pow,hxc,hz'])
  exact ⟨x,σ,ζ,hxc,hz,hσ⟩

private theorem scaled_irreducible {p q : ℤ} (hp : Prime p) (hq : ¬p ∣ q)
    {N : ℕ} (hn : 0 < N) :
    Irreducible (X^N - C ((p*q^(N-1) : ℤ) : ℚ)) := by
  have hprime : (Ideal.span {p}).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
    · intro eq
      have h : (1:ℤ) ∈ Ideal.span {p} := by rw [eq]; trivial
      rw [Ideal.mem_span_singleton] at h
      exact hp.not_isUnit (isUnit_of_dvd_one h)
    · intro a b h
      rw [Ideal.mem_span_singleton] at h
      rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact hp.dvd_or_dvd h
  have hm := monic_X_pow_sub_C (p*q^(N-1)) hn.ne'
  have hE : (X^N - C (p*q^(N-1))).IsEisensteinAt (Ideal.span {p}) := by
    apply hm.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    · intro n hn'
      rw [natDegree_X_pow_sub_C] at hn'
      rw [coeff_sub,coeff_C,coeff_X_pow]
      split_ifs <;> first | omega | simp [Ideal.mem_span_singleton]
    · rw [Ideal.span_singleton_pow]
      have hh : ¬ p^2 ∣ p * q^(N-1) := by
        rw [sq,mul_dvd_mul_iff_left hp.ne_zero]
        exact fun h => hq (hp.dvd_of_dvd_pow h)
      rw [coeff_sub,coeff_C,coeff_X_pow]
      split_ifs <;> first | omega | simpa [Ideal.mem_span_singleton] using hh
  have h := hE.irreducible hprime hm.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact hn)
  have e := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  simpa using e

theorem twist_fraction {p q : ℤ} (hp : Prime p) (hpp : 0 < p)
    (hqp : 0 < q) (hq : ¬p ∣ q) {N : ℕ} (hn : 0 < N) :
    HasTwist ((p:ℚ) / (q:ℚ)) N := by
  obtain ⟨x,σ,ζ,hx,hζ,hσ⟩ := twist_of_irreducible (by positivity) hn
    (scaled_irreducible hp hq hn)
  refine ⟨x/q,σ,ζ,?_,hζ,?_⟩
  · push_cast at hx ⊢
    rw [div_pow,hx]
    have hpow : (q:ℂ)^N = (q:ℂ)^(N-1)*q := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    have h0 : (q:ℂ) ≠ 0 := by exact_mod_cast hqp.ne'
    field_simp
  · push_cast
    rw [map_div₀,map_intCast,hσ,mul_div_assoc]

theorem HasTwist.inverse {c : ℚ} {N : ℕ} (h : HasTwist c N) :
    HasTwist c⁻¹ N := by
  obtain ⟨x,σ,ζ,hx,hζ,hσ⟩ := h
  refine ⟨x⁻¹,σ,ζ⁻¹,?_,hζ.inv,?_⟩
  · rw [Complex.ofReal_inv,inv_pow,hx,Rat.cast_inv]
  · rw [Complex.ofReal_inv,map_inv₀,hσ,mul_inv]

theorem four_twists (c : Radix) {N : ℕ} (hn : 0 < N) : HasTwist (radix c) N := by
  have h2 : Prime (2:ℤ) := by norm_num
  have h3 : Prime (3:ℤ) := by norm_num
  cases c with
  | two => simpa [radix] using twist_fraction h2 (by decide) (q:=1) (by decide) (by decide) hn
  | three => simpa [radix] using twist_fraction h3 (by decide) (q:=1) (by decide) (by decide) hn
  | threeHalves =>
    simpa [radix] using twist_fraction h3 (by decide) (q:=2) (by decide) (by decide) hn
  | fourThirds =>
    simpa [radix,inv_div] using
      (twist_fraction h3 (by decide) (q:=4) (by decide) (by decide) hn).inverse

private def conjugationQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

private def comm (σ : ℂ ≃ₐ[ℚ] ℂ) : ℂ ≃ₐ[ℚ] ℂ :=
  ((conjugationQ.trans σ).trans conjugationQ).trans σ.symm

private theorem comm_apply (σ : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ) :
    σ (comm σ z) = conj (σ (conj z)) := by
  change σ (σ.symm (conj (σ (conj z)))) = _
  rw [σ.apply_symm_apply]

private theorem conj_torsion {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z^n = 1) :
    conj z = z⁻¹ := by
  have h : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp
    rw [← norm_pow, hz, norm_one]
  exact (Complex.inv_eq_conj h).symm

private theorem comm_root (σ : ℂ ≃ₐ[ℚ] ℂ) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z^n = 1) :
    comm σ z = z := by
  have he : (σ z)^n = 1 := by rw [← map_pow,hz,map_one]
  apply σ.injective
  rw [comm_apply, conj_torsion hn hz, map_inv₀, map_inv₀, conj_torsion hn he, inv_inv]

private theorem comm_target (σ : ℂ ≃ₐ[ℚ] ℂ) (a b : ℚ) :
    comm σ (target a b) = target a b := by
  have hi := comm_root σ (by decide) Complex.I_pow_four
  have hs : comm σ (Real.sqrt 3:ℂ) = (Real.sqrt 3:ℂ) := by
    have eq : (σ (Real.sqrt 3:ℂ))^2 = (Real.sqrt 3:ℂ)^2 := by
      rw [← map_pow,sq3C,map_ofNat]
    apply σ.injective
    rw [comm_apply, Complex.conj_ofReal]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
    · rw [h,Complex.conj_ofReal]
    · rw [h,map_neg,Complex.conj_ofReal]
  simp only [target,map_mul,map_neg,map_add,map_ratCast,hi,hs]

theorem grid_rotation {c : ℚ} {N r : ℕ} {B : ℚ} {t z : ℂ}
    (hN : 0 < N) (hB : 1 < |B|) (he : |B| = c^r)
    (tw : HasTwist c N) (hz : IsPrimitiveRoot z N) (ht : t^N = (B : ℂ)⁻¹) :
    ∃ (τ : ℂ ≃ₐ[ℚ] ℂ) (ω : ℂ), IsPrimitiveRoot ω N ∧ τ ω = ω ∧
      (∀ a b : ℚ, τ (target a b) = target a b) ∧
      ∀ j : ℕ, τ ((t*z^j)⁻¹) = ω^(2*r)*(t*z^j)⁻¹ := by
  obtain ⟨x,σ,ζ,hx,hζ,hσ⟩ := tw
  let ω := σ.symm (ζ⁻¹)
  have hω : IsPrimitiveRoot ω N := hζ.inv.map_of_injective (f := σ.symm) σ.symm.injective
  have hrot : comm σ (x:ℂ) = ω^2*(x:ℂ) := by
    apply σ.injective
    unfold ω
    rw [comm_apply,Complex.conj_ofReal,map_mul,map_pow,σ.apply_symm_apply,hσ,
      map_mul,Complex.conj_ofReal,conj_torsion hN hζ.pow_eq_one]
    rw [← mul_assoc,sq,mul_assoc ζ⁻¹,inv_mul_cancel₀ (hζ.ne_zero hN.ne'),mul_one]
  refine ⟨comm σ,ω,hω,comm_root σ hN hω.pow_eq_one,comm_target σ,?_⟩
  have hsq : (B : ℂ)^2 = ((c:ℂ)^r)^2 := by
    have h : B^2 = (c^r)^2 := by rw [← he,sq_abs]
    exact_mod_cast h
  have hn : (B:ℂ) ≠ 0 := by
    have h : B ≠ 0 := by intro h; rw [h,abs_zero] at hB; norm_num at hB
    exact_mod_cast h
  have hxn : (x:ℂ)^r ≠ 0 := by
    intro e
    have h' : (c:ℂ)^r = 0 := by rw [← hx,← pow_mul,Nat.mul_comm,pow_mul,e,zero_pow hN.ne']
    rw [h',zero_pow (by decide : 2 ≠ 0)] at hsq
    exact pow_ne_zero 2 hn hsq
  intro j
  let u := (t*z^j)⁻¹ / (x:ℂ)^r
  have hu : u^(N*2) = 1 := by
    have hj : (z^j)^N = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    unfold u
    rw [pow_mul,div_pow,inv_pow,mul_pow,hj,mul_one,ht,inv_inv,
      ← pow_mul,Nat.mul_comm r N,pow_mul,hx,div_pow,hsq]
    exact div_self (hsq ▸ pow_ne_zero 2 hn)
  have hmul : (t*z^j)⁻¹ = u*(x:ℂ)^r := (div_mul_cancel₀ _ hxn).symm
  rw [hmul,map_mul,comm_root σ (Nat.mul_pos hN (by decide)) hu,map_pow,hrot,mul_pow,
    ← pow_mul]
  ring

#print axioms twist_of_irreducible
#print axioms twist_fraction
#print axioms four_twists
#print axioms grid_rotation

private def iterateQ (τ : ℂ ≃ₐ[ℚ] ℂ) : ℕ → ℂ →ₗ[ℚ] ℂ
  | 0 => LinearMap.id
  | n+1 => τ.toLinearMap.comp (iterateQ τ n)

private theorem iterateQ_eigen (τ : ℂ ≃ₐ[ℚ] ℂ) {x ω : ℂ} {s : ℕ}
    (hw : τ ω = ω) (hx : τ x = ω^s*x) (j : ℕ) :
    iterateQ τ j x = (ω^s)^j * x := by
  induction j with
  | zero => simp [iterateQ]
  | succ j ih =>
    change τ (iterateQ τ j x) = _
    rw [ih,map_mul,map_pow,map_pow,hw,hx,pow_succ, mul_assoc]

def offsetAverage (τ : ℂ ≃ₐ[ℚ] ℂ) (N : ℕ) : ℂ →ₗ[ℚ] ℂ :=
  (N:ℚ)⁻¹ • ∑ j ∈ Finset.range N, iterateQ τ j

theorem offsetAverage_eigen {N s : ℕ} (hn : 0 < N)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {x ω : ℂ} (hw : IsPrimitiveRoot ω N)
    (hf : τ ω = ω) (hx : τ x = ω^s*x) :
    offsetAverage τ N x = if N ∣ s then x else 0 := by
  have hsum : (∑ j ∈ Finset.range N, (ω^s)^j) = if N ∣ s then (N:ℂ) else 0 := by
    have he := BBP.Analytic.orthogonality hn hw s 0
    by_cases hd : N ∣ s
    · simpa [hd,Nat.dvd_iff_mod_eq_zero.mp hd] using he
    · have hh : s % N ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hd
      simpa [hd,hh] using he
  have h0 : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [offsetAverage,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [iterateQ_eigen τ hf hx,← Finset.sum_mul,hsum,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast]
  split
  · rw [← mul_assoc,inv_mul_cancel₀ h0,one_mul]
  · simp

private theorem offset_dvd {N : ℕ} (hn : 0 < N) (s k : ℕ) :
    N ∣ s*k ↔ N / Nat.gcd N s ∣ k := by
  let g := Nat.gcd N s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have he : g*(N/g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N s)
  have he' : g*(s/g) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right N s)
  have hc : Nat.Coprime (N/g) (s/g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_left
    obtain ⟨m,hm⟩ := h
    refine ⟨m,Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← Nat.mul_assoc,he',← Nat.mul_assoc,he,hm]
  · rintro ⟨m,hm⟩
    refine ⟨(s/g)*m,?_⟩
    change k = N/g*m at hm
    rw [hm]
    calc
      _ = (g*(s/g))*(N/g*m) := by rw [he']
      _ = (g*(N/g))*(s/g*m) := by ac_rfl
      _ = _ := by rw [he]

def unpad (l : ℕ) (A : ℕ → ℚ) (j : ℕ) : ℚ := A (l*j) / (l:ℚ)

theorem offsetAverage_weight {N s : ℕ} (hn : 0 < N)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {x ω : ℂ} (hw : IsPrimitiveRoot ω N)
    (hf : τ ω = ω) (hx : τ (x⁻¹) = ω^s*x⁻¹) (A : ℕ → ℚ) :
    let l := N / Nat.gcd N s
    offsetAverage τ N (rawWeight N A x) = rawWeight N (pad 1 l (unpad l A)) x := by
  let l := N / Nat.gcd N s
  have he : l * Nat.gcd N s = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N s)
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  change offsetAverage τ N (rawWeight N A x) = rawWeight N (pad 1 l (unpad l A)) x
  rw [rawWeight,rawWeight,map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hk : τ (((-(A k / (N : ℚ)) : ℚ) : ℂ) * (x⁻¹)^k) =
      ω^(s*k) * (((-(A k / (N : ℚ)) : ℚ) : ℂ) * (x⁻¹)^k) := by
    rw [map_mul,map_ratCast,map_pow,hx,mul_pow,pow_mul]
    ring
  rw [offsetAverage_eigen hn hw hf hk]
  simp only [offset_dvd hn]
  by_cases hd : l ∣ k
  · obtain ⟨j,rfl⟩ := hd
    rw [ite_eq_left (show N / Nat.gcd N s ∣ l*j from dvd_mul_right l j), pad_at 1 hl,
      unpad,pow_one,mul_div_cancel₀ _ (by positivity : (l:ℚ) ≠ 0)]
  · rw [ite_eq_right hd,pad,ite_eq_right hd]
    simp

theorem W_shorten_of_twist (baker : BakerIndependence)
    {c : ℚ} {N r : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    (he : |B| = c ^ r) (tw : HasTwist c N) :
    W N B ≤ W (Nat.gcd N (2*r)) B := by
  intro x hx
  obtain ⟨⟨a,b,e⟩,A,hA⟩ := mem_W.mp hx
  change x = realValue a b at e
  subst x
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hN
  have hz := Complex.isPrimitiveRoot_exp N hN.ne'
  obtain ⟨τ,ω,hw,hf,hu,hrot⟩ := grid_rotation hN hB he tw hz ht
  let l := N / Nat.gcd N (2*r)
  have hlN : l * Nat.gcd N (2*r) = N := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hlN; omega)
  refine mem_W.mpr ⟨⟨a,b,rfl⟩,unpad l A,?_⟩
  apply (pad_iff 1 B _ _ hl _).mp
  rw [hlN]
  apply (raw_log_iff hN hB hz ht _ a b).mpr
  have tr := raw_transport baker hN hB hz ht hA (offsetAverage τ N)
  have htarg : offsetAverage τ N (target a b) = target a b := by
    have h := offsetAverage_eigen hN hw hf (s := 0) (x := target a b) (by simp [hu])
    simpa using h
  rw [htarg] at tr
  refine Eq.trans ?_ tr
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [offsetAverage_weight hN hw hf (hrot j.val) A]

theorem W_shorten (baker : BakerIndependence) (c : Radix)
    {N r : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|) (_hr : 0 < r)
    (he : |B| = radix c ^ r) : W N B ≤ W (Nat.gcd N (2*r)) B :=
  W_shorten_of_twist baker hN hB he (four_twists c hN)

theorem W_gcd_eq (baker : BakerIndependence) (c : Radix)
    {N r : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|) (hr : 0 < r)
    (he : |B| = radix c ^ r) : W N B = W (Nat.gcd N (2*r)) B := by
  apply le_antisymm (W_shorten baker c hN hB hr he)
  have hp := Nat.gcd_pos_of_pos_left (2*r) hN
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left N (2*r))
  have hl : 0 < N / Nat.gcd N (2*r) := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_mul] at hd
    omega)
  exact W_mono hp ⟨1,_,by decide,hl,by simp,by rw [one_mul,hd]⟩

#print axioms offsetAverage_eigen
#print axioms offsetAverage_weight
#print axioms W_shorten_of_twist
#print axioms W_shorten
#print axioms W_gcd_eq

/-- A primitive positive rational has no expression as a nontrivial
positive integral power of another positive rational. -/
def PrimitiveRadical (c : ℚ) : Prop :=
  0 < c ∧ ∀ u : ℚ, 0 < u → ∀ m : ℕ, 1 < m → c ≠ u^m

theorem primitive_degree {c q : ℚ} {N d : ℕ} (hc : PrimitiveRadical c)
    (hn : 0 < N) (h : q^N = c^d) : N ∣ d := by
  have hq : q ≠ 0 := by
    intro he
    rw [he,zero_pow hn.ne'] at h
    exact pow_ne_zero d hc.1.ne' h.symm
  let g := Nat.gcd N d
  let l := N/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hl : l*g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N d)
  let u := c ^ (Nat.gcdA N d) * q ^ (Nat.gcdB N d)
  have haux (y : ℚ) (k : ℤ) : (y^k)^N = y^((N:ℤ)*k) := by
    rw [mul_comm,zpow_mul,zpow_natCast]
  have he : u^N = c^g := by
    unfold u
    rw [mul_pow,haux,haux, zpow_mul q,zpow_natCast,h,← zpow_natCast c d,
      ← zpow_mul, ← zpow_add₀ hc.1.ne', ← Nat.gcd_eq_gcd_ab,zpow_natCast]
  have he' : c = |u|^l := by
    have eq : c^g = (|u|^l)^g := by
      rw [← pow_mul,hl,← abs_pow,he,abs_of_pos (pow_pos hc.1 g)]
    exact (pow_left_inj₀ hc.1.le (pow_nonneg (abs_nonneg u) l) hg.ne').mp eq
  by_cases hm : 1 < l
  · have hu : 0 < |u| := abs_pos.mpr (mul_ne_zero
      (zpow_ne_zero _ hc.1.ne') (zpow_ne_zero _ hq))
    exact (hc.2 _ hu l hm he').elim
  have hpos : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hl; omega)
  rw [show l = 1 by omega,one_mul] at hl
  exact hl ▸ (show g ∣ d from Nat.gcd_dvd_right _ _)

/-- The minimal polynomial has full binomial degree because the norm
of its real root has Nth power equal to c raised to the extension degree. -/
theorem primitive_binomial {c : ℚ} {N : ℕ} (hc : PrimitiveRadical c)
    (hn : 0 < N) : Irreducible (X^N - C c) := by
  let x : ℝ := (c:ℝ) ^ ((N:ℝ)⁻¹)
  have hx : x^N = (c:ℝ) := by
    have hp : 0 < (c:ℝ) := by exact_mod_cast hc.1
    unfold x
    rw [← Real.rpow_mul_natCast hp.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hm := monic_X_pow_sub_C c hn.ne'
  have ha : aeval x (X^N-C c) = 0 := by simp [hx]
  have hi : IsIntegral ℚ x := ⟨_,hm,ha⟩
  let K := IntermediateField.adjoin ℚ ({x} : Set ℝ)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let u : K := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hu : u^N = algebraMap ℚ K c := by
    apply Subtype.ext
    simpa [u] using hx
  have hnorm : (Algebra.norm ℚ u)^N = c^Module.finrank ℚ K := by
    rw [← map_pow,hu,Algebra.norm_algebraMap]
  have hdiv := primitive_degree hc hn hnorm
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdegree : (X^N-C c).natDegree ≤ (minpoly ℚ x).natDegree := by
    rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hi]
    exact Nat.le_of_dvd hd hdiv
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd ℚ x ha) hdegree]
  exact minpoly.irreducible hi

theorem W_shorten_primitive (baker : BakerIndependence)
    {c : ℚ} {N r : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    (he : |B| = c^r) (hc : PrimitiveRadical c) :
    W N B ≤ W (Nat.gcd N (2*r)) B :=
  W_shorten_of_twist baker hN hB he
    (twist_of_irreducible hc.1 hN (primitive_binomial hc hN))

#print axioms primitive_degree
#print axioms primitive_binomial
#print axioms W_shorten_primitive

private theorem num_den_pos {x : ℚ} (hx : 1 < x) :
    (x.num.natAbs : ℚ) / x.den = x ∧ x.den < x.num.natAbs := by
  have hp := Rat.num_pos.mpr (show 0 < x by linarith)
  have hn : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    have e := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg hp.le)
    simpa only [Int.cast_natCast] using e
  have he : (x.num.natAbs : ℚ) / x.den = x := by rw [hn,x.num_div_den]
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have h' : (1:ℚ) < (x.num.natAbs:ℚ) / x.den := by rw [he]; exact hx
  rw [lt_div_iff₀ hd,one_mul] at h'
  exact ⟨he,by exact_mod_cast h'⟩

theorem primitive_power {x : ℚ} (hx : 1 < x) :
    ∃ (c : ℚ) (r : ℕ), 1 < c ∧ PrimitiveRadical c ∧ 0 < r ∧ x = c^r := by
  have ind (n : ℕ) : ∀ y : ℚ, y.num.natAbs = n → 1 < y →
      ∃ (c : ℚ) (r : ℕ), 1 < c ∧ PrimitiveRadical c ∧ 0 < r ∧ y = c^r := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hny hy
      by_cases h : PrimitiveRadical y
      · exact ⟨y,1,hy,h,by decide,by simp⟩
      have h' : ¬ (∀ u : ℚ, 0 < u → ∀ m : ℕ, 1 < m → y ≠ u^m) :=
        fun e => h ⟨by linarith,e⟩
      push Not at h'
      obtain ⟨u,hu,m,hm,he⟩ := h'
      have hu' : 1 < u := by
        by_contra! hle
        rw [he] at hy
        exact (not_le.mpr hy) (pow_le_one₀ hu.le hle)
      have hnum : 1 < u.num.natAbs := lt_of_le_of_lt u.den_pos (num_den_pos hu').2
      have hlt : u.num.natAbs < n := by
        rw [← hny,he,Rat.num_pow,Int.natAbs_pow]
        simpa using Nat.pow_lt_pow_right hnum hm
      obtain ⟨c,r,hc,hp,hr,he'⟩ := ih _ hlt u rfl hu'
      exact ⟨c,r*m,hc,hp,Nat.mul_pos hr (by omega),by rw [he,he',pow_mul]⟩
  exact ind _ x rfl hx

theorem primitive_divides (baker : BakerIndependence)
    {c : ℚ} {N r : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    (he : |B| = c^r) (hc : PrimitiveRadical c) (hpr : Primitive W N B) :
    N ∣ 2*r := by
  let g := Nat.gcd N (2*r)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hN
  have hgn : g ∣ N := Nat.gcd_dvd_left _ _
  rcases (Nat.le_of_dvd hN hgn).eq_or_lt with h|h
  · exact h ▸ (show g ∣ 2*r from Nat.gcd_dvd_right _ _)
  obtain ⟨l,hl⟩ := hgn
  have hl' : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hl; omega)
  have lift : Lifts g B N B := ⟨1,l,by decide,hl',by simp,by rw [one_mul,mul_comm]; exact hl⟩
  exfalso
  apply hpr
  apply le_antisymm _ (old_le_W _ _)
  intro x hx
  exact Submodule.subset_span ⟨g,B,hg,hB,lift,h,W_shorten_primitive baker hN hB he hc hx⟩

theorem normal_radix_data (baker : BakerIndependence)
    {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|) :
    ∃ U V r : ℕ, 0 < V ∧ V < U ∧ U.Coprime V ∧ (∀ t : ℕ, U*V ≠ t^2) ∧
      PrimitiveRadical ((U:ℚ)/V) ∧ 0 < r ∧ |B| = ((U:ℚ)/V)^r ∧
      W N B = W (Nat.gcd N (2*r)) B := by
  obtain ⟨c,r,hc,hp,hr,he⟩ := primitive_power hB
  obtain ⟨hq,hu⟩ := num_den_pos hc
  have hgn := Nat.gcd_dvd_left N (2*r)
  have hp' := Nat.gcd_pos_of_pos_left (2*r) hN
  have hd := Nat.div_mul_cancel hgn
  have hl : 0 < N / Nat.gcd N (2*r) := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_mul] at hd
    omega)
  have hsub := W_mono hp' (show Lifts (Nat.gcd N (2*r)) B N B from
    ⟨1,_,by decide,hl,by simp,by rw [one_mul,hd]⟩)
  refine ⟨c.num.natAbs,c.den,r,c.den_pos,hu,c.reduced,?_,by rw [hq]; exact hp,hr,?_,
    le_antisymm (W_shorten_primitive baker hN hB he hp) hsub⟩
  · intro t ht
    have ht' : 0 < t := Nat.pos_of_ne_zero (by
      intro e
      rw [e,zero_pow (by decide : 2 ≠ 0)] at ht
      exact (Nat.mul_pos (lt_trans c.den_pos hu) c.den_pos).ne' ht)
    have hd : (0:ℚ) < c.den := by exact_mod_cast c.den_pos
    apply hp.2 ((t:ℚ)/c.den) (by positivity) 2 (by decide)
    have h : (c.num.natAbs:ℚ) * c.den = (t:ℚ)^2 := by exact_mod_cast ht
    exact hq.symm.trans (by field_simp; exact h)
  · rw [hq,he]

theorem primitive_radix_data (baker : BakerIndependence)
    {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|) (hpr : Primitive W N B) :
    ∃ U V r : ℕ, 0 < V ∧ V < U ∧ U.Coprime V ∧ (∀ t : ℕ, U*V ≠ t^2) ∧
      PrimitiveRadical ((U:ℚ)/V) ∧ 0 < r ∧ |B| = ((U:ℚ)/V)^r ∧ N ∣ 2*r := by
  obtain ⟨U,V,r,hv,hu,hcop,hs,hp,hr,he,_⟩ := normal_radix_data baker hN hB
  exact ⟨U,V,r,hv,hu,hcop,hs,hp,hr,he,primitive_divides baker hN hB he hp hpr⟩

#print axioms normal_radix_data
#print axioms primitive_power
#print axioms primitive_divides
#print axioms primitive_radix_data
end BBP.Plane
end

-- RadixBounds.lean
/-!
# An arithmetic exclusion for the degree-one plane

For radical order one, the local test at a maximal order leaves only
a unit norm or a single imprimitive prime. The following argument avoids
the high-radical-order enumeration of Section 12. It requires the orbit
and local inputs explicitly and never assumes a list of possible radices.
-/
namespace BBP.Plane
open BBP.Dimension

theorem plane_small_radix {U V : ℕ} {B : ℚ} (hv : 0 < V) (hvu : V < U)
    (hc : U.Coprime V) (hs : ∀ t : ℕ, U*V ≠ t^2) (hu : U < 5)
    (hb : powerOf ((U:ℚ)/V) B) :
    powerOf 2 B ∨ powerOf 3 B ∨ powerOf (3/2) B ∨ powerOf (4/3) B := by
  have small : ∀ u v : Fin 5, 0 < v.val → v.val < u.val → u.val.Coprime v.val →
      u.val*v.val ≠ 2^2 →
      (u.val = 2 ∧ v.val = 1) ∨ (u.val = 3 ∧ v.val = 1) ∨
      (u.val = 3 ∧ v.val = 2) ∨ (u.val = 4 ∧ v.val = 3) := by decide +kernel
  have h := small ⟨U,hu⟩ ⟨V,hvu.trans hu⟩ hv hvu hc (hs 2)
  change (U = 2 ∧ V = 1) ∨ (U = 3 ∧ V = 1) ∨ (U = 3 ∧ V = 2) ∨ (U = 4 ∧ V = 3) at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; norm_num at hb; exact hb
  · right; left; norm_num at hb; exact hb
  · right; right; left; norm_num at hb ⊢; exact hb
  · right; right; right; norm_num at hb ⊢; exact hb

theorem plane_order_radix {U V : ℕ} {B : ℚ} (hv : 0 < V) (hvu : V < U)
    (hc : U.Coprime V) (hs : ∀ t : ℕ, U*V ≠ t^2) (ho : PlaneOrder U V)
    (hb : powerOf ((U:ℚ)/V) B) :
    powerOf 2 B ∨ powerOf 3 B ∨ powerOf (3/2) B ∨ powerOf (4/3) B :=
  plane_small_radix hv hvu hc hs (plane_order_small hv hvu hc ho) hb

#print axioms plane_order_small
#print axioms plane_small_radix
#print axioms plane_order_radix
end BBP.Plane

namespace BBP.Plane
open BBP.Dimension Polynomial

/-!
## The lower bounds from the full primitive-root products

In a split orbit each primitive n-th root is assigned one of its two
square roots. The bound is uniform over all these choices.
-/

private theorem plane_rb_norm (x y : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(x : ℂ) - (y : ℂ)*z‖^2 = x^2 + y^2 - 2*x*y*z.re := by
  have h : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im]
  linear_combination y^2 * h

private theorem plane_rb_norm_one (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖^2 = 2 - 2*z.re := by
  have h := plane_rb_norm 1 1 z hz
  norm_num at h
  exact h

theorem plane_rb_single_factor (U V : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ((U:ℝ)*V) * ‖1-z‖^2 ≤ ‖(U:ℂ) - V*z‖^2 := by
  rw [plane_rb_norm_one z hz,← Complex.ofReal_natCast U,← Complex.ofReal_natCast V,
    plane_rb_norm _ _ _ hz]
  nlinarith [sq_nonneg ((U:ℝ)-V)]

theorem plane_rb_half_factor (U V : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (w : ℂ) (hw : w^2 = z) :
    (U:ℝ) * ‖1-z‖^2 ≤ 4 * ‖(Real.sqrt V : ℂ) - (Real.sqrt U : ℂ)*w‖^2 := by
  have hn : ‖w‖ = 1 := by
    have h : ‖w‖^2 = 1 := by rw [← norm_pow,hw,hz]
    nlinarith [norm_nonneg w]
  have h : z.re = 2*w.re^2 - 1 := by
    have e : w.re*w.re + w.im*w.im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hn,one_pow]
    rw [← hw,pow_two,Complex.mul_re]
    linear_combination -e
  rw [plane_rb_norm_one z hz,h,plane_rb_norm _ _ _ hn]
  have eu : (U:ℝ) * (2 - 2 * (2*w.re^2 - 1)) =
      (Real.sqrt U)^2 * (2 - 2 * (2*w.re^2 - 1)) := by
    rw [Real.sq_sqrt (by positivity)]
  rw [eu]
  nlinarith [sq_nonneg (Real.sqrt V - Real.sqrt U * w.re)]

private theorem plane_rb_at_one {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ ∏ ζ ∈ primitiveRoots n ℂ, ‖1-ζ‖^2 := by
  have hroot := Complex.isPrimitiveRoot_exp n (by omega)
  have he : eval (1:ℂ) (cyclotomic n ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, (1-ζ) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hroot]
    simp [eval_prod]
  rw [Finset.prod_pow,← norm_prod,← he]
  by_cases h : ¬ IsPrimePow n
  · rw [eval_one_cyclotomic_of_not_isPrimePow (by omega : n ≠ 1) h,norm_one,one_pow]
  · obtain ⟨p,k,hp,_,hk⟩ := (isPrimePow_nat_iff n).mp (not_not.mp h)
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have : Fact (p.Prime) := ⟨hp⟩
      rw [← hk,eval_one_cyclotomic_prime_pow k,← Complex.ofReal_natCast p,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      nlinarith

theorem plane_rb_product {n : ℕ} (hn : 3 ≤ n) (a b : ℝ) (ha : 0 ≤ a)
    (F : ℂ → ℂ) (h : ∀ ζ ∈ primitiveRoots n ℂ, a * ‖1-ζ‖^2 ≤ b * ‖F ζ‖^2) :
    a^n.totient ≤ b^n.totient * (∏ ζ ∈ primitiveRoots n ℂ, ‖F ζ‖)^2 := by
  have hc := (Complex.isPrimitiveRoot_exp n (by omega)).card_primitiveRoots
  calc
    _ ≤ a^n.totient * (∏ ζ ∈ primitiveRoots n ℂ, ‖1-ζ‖^2) :=
      le_mul_of_one_le_right (pow_nonneg ha _) (plane_rb_at_one hn)
    _ = ∏ ζ ∈ primitiveRoots n ℂ, a * ‖1-ζ‖^2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,hc]
    _ ≤ ∏ ζ ∈ primitiveRoots n ℂ, b * ‖F ζ‖^2 :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg ha (sq_nonneg _)) h
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,hc,Finset.prod_pow]

theorem unsplit_norm_bound {n U V T : ℕ} (hn : 3 ≤ n)
    (he : (T:ℝ) = ∏ ζ ∈ primitiveRoots n ℂ, ‖(U:ℂ) - V*ζ‖) :
    (U*V)^n.totient ≤ T^2 := by
  have h := plane_rb_product hn ((U:ℝ)*V) 1 (by positivity) (fun ζ => (U:ℂ) - V*ζ)
    (fun ζ hζ => by
      rw [one_mul]
      exact plane_rb_single_factor U V ζ ((isPrimitiveRoot_of_mem_primitiveRoots hζ).norm'_eq_one (by omega)))
  rw [← he,one_pow,one_mul] at h
  exact_mod_cast h

theorem split_norm_bound {n U V T : ℕ} (hn : 3 ≤ n)
    (η : ℂ → ℂ) (hw : ∀ ζ ∈ primitiveRoots n ℂ, (η ζ)^2 = ζ)
    (he : (T:ℝ) = ∏ ζ ∈ primitiveRoots n ℂ, ‖(Real.sqrt V : ℂ) - (Real.sqrt U : ℂ)*η ζ‖) :
    U^n.totient ≤ 4^n.totient * T^2 := by
  have h := plane_rb_product hn U 4 (by positivity)
    (fun ζ => (Real.sqrt V : ℂ) - (Real.sqrt U : ℂ)*η ζ)
    (fun ζ hζ => plane_rb_half_factor U V ζ
       ((isPrimitiveRoot_of_mem_primitiveRoots hζ).norm'_eq_one (by omega)) (η ζ) (hw ζ hζ))
  rw [← he] at h
  exact_mod_cast h

def PlaneOrbit (U V : ℕ) : Prop :=
  (∃ k t : ℕ, U + V = 2^k ∧ U*V = 3*t^2) ∨
  ∃ n T : ℕ, 3 ≤ n ∧
    (T = 1 ∨ (T.Prime ∧ T ∣ n ∧ ¬ T ∣ U*V ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ T)) ∧
    ((T:ℝ) = (∏ ζ ∈ primitiveRoots n ℂ, ‖(U:ℂ) - V*ζ‖) ∨
      ∃ (d g : ℕ) (η : ℂ → ℂ), 2 ≤ d ∧ U*V = d*g^2 ∧
        (d ∣ n ∧ (2 ∣ d → 4 ∣ n)) ∧
        (∀ ζ ∈ primitiveRoots n ℂ, (η ζ)^2 = ζ) ∧
        (T:ℝ) = ∏ ζ ∈ primitiveRoots n ℂ, ‖(Real.sqrt V : ℂ) - (Real.sqrt U : ℂ)*η ζ‖)

theorem plane_orbit_order {U V : ℕ} (h : PlaneOrbit U V) : PlaneOrder U V := by
  rcases h with h|⟨n,T,hn,hT,he⟩
  · exact Or.inl h
  refine Or.inr ⟨n,T,hn,hT,?_⟩
  rcases he with he|⟨d,g,η,hd,he,hdisc,hw,ht⟩
  · exact Or.inl (unsplit_norm_bound hn he)
  · exact Or.inr ⟨d,g,hd,he,hdisc,split_norm_bound hn η hw ht⟩

#print axioms unsplit_norm_bound
#print axioms split_norm_bound
#print axioms plane_orbit_order
end BBP.Plane

noncomputable section
namespace BBP.Plane
open BBP.Coordinates Polynomial
open scoped ComplexConjugate

/-!
## Maximum squared phase order at most two

Project onto one rational coordinate and subtract the complex conjugate.
Only the two imaginary phases remain. Their logarithm quotient would be
a root of unity with rational trace strictly between zero and two.
-/

private theorem rb_aeval (P : Polynomial ℚ) {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact (grid_rat q).mul (hz.pow n)

private theorem rb_roots {x : ℂ} (h : x^4 = 1) :
    x = 1 ∨ x = -1 ∨ x = Complex.I ∨ x = -Complex.I := by
  have he : (x^2)^2 = (1:ℂ)^2 := by rw [← pow_mul,one_pow]; exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · rw [← one_pow 2] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [← Complex.I_sq] at e
    exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp e))

private theorem rb_trace {c : ℚ} (hc : 1 < c) {t : ℂ} (ht : (c:ℂ)*t^2 = -1)
    (hu : 1+t ≠ 0) (hv : 1-t ≠ 0)
    {q y : ℚ} (hy : y ≠ 0)
    (h : (q:ℂ)*(Complex.log (1+t) - Complex.log (1-t)) =
      (y:ℂ)*(Real.pi*Complex.I)) : c = 3 := by
  let s := 2*(c-1)/(c+1)
  have cp : 0 < c+1 := by linarith
  have hc' : (c:ℂ)+1 ≠ 0 := by exact_mod_cast cp.ne'
  have ht' : (1+t)/(1-t) + (1-t)/(1+t) = (s:ℂ) := by
    rw [div_add_div _ _ hv hu,div_eq_iff (mul_ne_zero hv hu)]
    unfold s
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff hc']
    linear_combination 4*ht
  have hd : s.den = 1 := by
    by_contra h'
    exact trace_obstruction hu hv ht' h' hy h
  have h₁ : 0 < s := div_pos (by nlinarith) cp
  have h₂ : s < 2 := (div_lt_iff₀ cp).mpr (by linarith)
  have hn := (Rat.den_eq_one_iff s).mp hd
  rw [← hn] at h₁ h₂
  have h₃ : 0 < s.num := by exact_mod_cast h₁
  have h₄ : s.num < 2 := by exact_mod_cast h₂
  have h₅ : s = 1 := by rw [← hn, show s.num = 1 by omega]; norm_num
  have he := (div_eq_iff cp.ne').mp h₅
  linarith

theorem quartic_support (baker : BakerIndependence) {N : ℕ} {a b c : ℚ}
    (hc : 1 < c) (hx : realValue a b ≠ 0) (P : Polynomial ℚ) (η : Fin N → ℂ)
    (hs : ∀ j, aeval ((Real.sqrt c : ℂ) * η j) P ≠ 0 → η j ^ 4 = 1)
    (hlog : (∑ j, aeval ((Real.sqrt c : ℂ) * η j) P *
      Complex.log (1 - ((Real.sqrt c : ℂ) * η j)⁻¹)) =
      target a b * (Real.pi * Complex.I)) : c = 3 := by
  classical
  let R : ℂ := (Real.sqrt (c:ℝ) : ℂ)
  have hc' : 1 < (c:ℝ) := by exact_mod_cast hc
  have hR : R^2 = (c:ℂ) := by
    unfold R
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith)]
    simp
  have ha : IsAlgebraic ℚ R := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [hR]
    exact grid_rat c
  have hn : 1 < ‖R‖ := by
    have e : ‖R‖^2 = (c:ℝ) := by
      rw [← norm_pow,hR,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    nlinarith [norm_nonneg R]
  let y : Fin N → ℂ := fun j => if η j ^ 4 = 1 then η j else 1
  have h4 (j : Fin N) : y j ^ 4 = 1 := by unfold y; split <;> first | assumption | exact one_pow _
  have hy (j : Fin N) : IsAlgebraic ℚ (y j) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 4)
    rw [h4]
    exact isAlgebraic_one
  let δ := fun j => 1 - (R * y j)⁻¹
  have hp (x : ℂ) (h : x^4 = 1) : 0 < (1 - (R*x)⁻¹).re := by
    have hn' : ‖x‖ = 1 := by
      rcases rb_roots h with rfl|rfl|rfl|rfl <;> simp
    have hl : ‖(R*x)⁻¹‖ < 1 := by
      rw [norm_inv,norm_mul,hn',mul_one]
      exact inv_lt_one_of_one_lt₀ hn
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr (lt_of_le_of_lt (Complex.re_le_norm _) hl)
  have hnz (j : Fin N) : δ j ≠ 0 := by
    have h : 0 < (δ j).re := hp _ (h4 j)
    intro e
    rw [e,Complex.zero_re] at h
    exact (lt_irrefl _ h)
  have hw (j : Fin N) : aeval (R * η j) P ∈ algebraicField := by
    by_cases h : aeval (R * η j) P = 0
    · rw [h]; exact algebraicField.zero_mem
    · have ht : IsAlgebraic ℚ (η j) := by
        apply IsAlgebraic.of_pow (by decide : 0 < 4)
        rw [hs j h]
        exact isAlgebraic_one
      exact rb_aeval P (ha.mul ht)
  let w : Fin N → algebraicField := fun j => ⟨_,hw j⟩
  have he : (∑ j, (w j : ℂ)*Complex.log (δ j)) =
      target a b * (Real.pi*Complex.I) := by
    rw [← hlog]
    refine Finset.sum_congr rfl ?_
    intro j _
    change aeval (R * η j) P * Complex.log (1-(R*y j)⁻¹) =
      aeval (R * η j) P * Complex.log (1-(R*η j)⁻¹)
    by_cases h : aeval (R * η j) P = 0
    · rw [h,zero_mul,zero_mul]
    · rw [show y j = η j from ite_eq_left (hs j h)]
  obtain ⟨F,hF,_⟩ := imaginary_test hx
  let incl : algebraicField →ₗ[ℚ] ℂ :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by intro q x; simp [Algebra.smul_def] }
  let q := fun j => F (w j : ℂ)
  have g : (∑ j, (q j : ℂ)*Complex.log (δ j)) =
      (F (target a b) : ℂ)*(Real.pi*Complex.I) :=
    transport_pi (K := algebraicField) baker (fun x => x.property) δ hnz
      (fun j => isAlgebraic_one.sub (ha.mul (hy j)).inv) w
      ⟨_,grid_target a b⟩ ((QCoord F).comp incl) he
  let t := R⁻¹ * Complex.I
  have ht : (c:ℂ)*t^2 = -1 := by
    have hR' : R ≠ 0 := by intro e; rw [e,norm_zero] at hn; linarith
    unfold t
    rw [← hR,mul_pow,inv_pow,Complex.I_sq,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hR'),one_mul]
  have hI : 1 - (R*Complex.I)⁻¹ = 1+t := by simp [t,mul_comm]
  have hI' : 1 - (R*(-Complex.I))⁻¹ = 1-t := by simp [t,mul_comm]
  have hu : 1+t ≠ 0 := by
    rw [← hI]
    intro e
    have h := hp _ Complex.I_pow_four
    rw [e,Complex.zero_re] at h
    exact lt_irrefl _ h
  have hv : 1-t ≠ 0 := by
    rw [← hI']
    intro e
    have h := hp (-Complex.I) (by norm_num [Complex.I_pow_four])
    rw [e,Complex.zero_re] at h
    exact lt_irrefl _ h
  let s := fun j => if y j = Complex.I then q j else if y j = -Complex.I then -q j else 0
  have hR' : conj R = R := Complex.conj_ofReal _
  have hp' : (1:ℂ) ≠ Complex.I := by intro e; simpa using congrArg Complex.re e
  have hm' : (1:ℂ) ≠ -Complex.I := by intro e; simpa using congrArg Complex.re e
  have hi : -Complex.I ≠ Complex.I := by intro e; have h := congrArg Complex.im e; norm_num at h
  have hm : (-1:ℂ) ≠ Complex.I := by intro e; have h := congrArg Complex.re e; norm_num at h
  have point (j : Fin N) :
      ((s j : ℚ) : ℂ) * (Complex.log (1+t)-Complex.log (1-t)) =
      (q j : ℂ)*Complex.log (δ j) - conj ((q j : ℂ)*Complex.log (δ j)) := by
    have harg : (δ j).arg ≠ Real.pi := by
      intro h
      exact (not_lt_of_ge (hp _ (h4 j)).le) (Complex.arg_eq_pi_iff.mp h).1
    have e : conj (δ j) = 1 - (R * conj (y j))⁻¹ := by simp [δ,hR']
    rw [map_mul,map_ratCast,← Complex.log_conj _ harg,e]
    unfold δ s
    rcases rb_roots (h4 j) with h|h|h|h
    · simp [h,hp',hm']
    · simp [h,hp',hm]
    · rw [h,Complex.conj_I,hI,hI',ite_eq_left rfl,mul_sub]
    · rw [h,map_neg,Complex.conj_I,neg_neg,hI,hI',ite_eq_right hi,ite_eq_left rfl]
      push_cast
      ring
  apply rb_trace hc ht hu hv (q := ∑ j, s j)
    (y := 2 * F (target a b)) (mul_ne_zero (by norm_num) hF)
  rw [Rat.cast_sum,Finset.sum_mul]
  simp_rw [point]
  rw [Finset.sum_sub_distrib,← map_sum,g]
  simp only [map_mul,map_ratCast,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

#print axioms quartic_support
end BBP.Plane
end

-- GridCompress.lean
/-!
# Compression onto the fixed phase grid

A nonzero Fourier coefficient forces the *entire* fibre of a power map
onto the allowed grid. The map on that fibre also fixes the sign of the
base. The logarithmic identity is reindexed only on its nonzero terms.
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform

namespace Compression

def mu (c : Radix) := standardRoot ^ (120 / M c)
def node (c : Radix) (d i : ℕ) := radius c ^ d * mu c ^ i
variable {c : Radix} {N d r e : ℕ} {B a b : ℚ} {A : ℕ → ℚ}

theorem mu_prim (c : Radix) : IsPrimitiveRoot (mu c) (M c) := by
  exact IsPrimitiveRoot.pow (by decide : 0 < 120) CoreData.primitive_root
    (show 120 = 120 / M c * M c by cases c <;> decide)

theorem rad_nz (c : Radix) : radius c ≠ 0 := by
  intro h
  have k := radius_square c
  rw [h] at k
  cases c <;> norm_num [radix] at k

theorem mp (c : Radix) : 0 < M c := by cases c <;> decide

theorem mu_mod (c : Radix) (i : ℕ) : mu c ^ (i % M c) = mu c ^ i := by
  rw [(mu_prim c).eq_orderOf]
  exact pow_mod_orderOf _ _

theorem node_eq (c : Radix) (d j : ℕ) :
    node c d (d*j % M c) = point standardRoot c d j := by
  rw [node,mu_mod,mu,← pow_mul,point]
  ring_nf

theorem node_one (c : Radix) (j : ℕ) :
    node c 1 j = point standardRoot c 1 j := by
  rw [node,point,mu,← pow_mul,Nat.mul_one]

theorem node_inj (c : Radix) (d : ℕ) :
    Function.Injective (fun i : Fin (M c) => node c d i.val) := by
  intro i j h
  exact Fin.ext ((mu_prim c).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (pow_ne_zero d (rad_nz c)) h))

theorem fibre (hs : PositivePhase) (hn : 0 < N) (hr : 0 < r) (he : d*N = 2*r)
    (hb : |B| = radix c ^ r) (hsg : B = (-1 : ℚ)^e * radix c ^ r)
    (hx : realValue a b ≠ 0) (ha : HasSum (term 1 B N A) (realValue a b * Real.pi))
    (y : ℂ) (hy : y^N = (B:ℂ)) (hw : rawWeight N A y⁻¹ ≠ 0) :
    ∃ j, FullCoset c d j ∧ y = node c d (d*j % M c) ∧
      (standardRoot ^ ((120 / M c) * j)) ^ (2*r) = (-1 : ℂ)^e := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; omega)
  obtain ⟨x,hx'⟩ := IsAlgClosed.exists_pow_nat_eq y hd
  have hB : x^(2*r) = (B:ℂ) := by rw [← he,pow_mul,hx',hy]
  obtain ⟨j,hj,_,hjx⟩ := signed_orbit hs hn hr he hb hx ha x hB (by rw [hx']; exact hw)
  rw [pow_mul] at hjx
  change x = radius c * mu c ^ j at hjx
  have allw (w : ℂ) (h : w^d = 1) :
      ∃ k < M c, k ∈ phases c ∧ mu c ^ j * w = mu c ^ k := by
    have h1 : (x*w)^d = y := by rw [mul_pow,hx',h,mul_one]
    have h2 : (x*w)^(2*r) = (B:ℂ) := by rw [← he,pow_mul,h1,hy]
    obtain ⟨k,hk,hk',hkw⟩ := signed_orbit hs hn hr he hb hx ha (x*w) h2
      (by rw [h1]; exact hw)
    rw [hjx,mul_assoc,pow_mul] at hkw
    exact ⟨k,hk,hk',mul_left_cancel₀ (rad_nz c) hkw⟩
  have hdM : d ∣ M c := by
    have ht := Complex.isPrimitiveRoot_exp d hd.ne'
    obtain ⟨k,_,_,hk⟩ := allw _ ht.pow_eq_one
    have h1 (s : ℕ) : (mu c ^ s) ^ M c = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,(mu_prim c).pow_eq_one,one_pow]
    have hp := congrArg (fun z : ℂ => z ^ M c) hk
    rw [mul_pow,h1,h1,one_mul] at hp
    exact ht.dvd_of_pow_eq_one _ hp
  refine ⟨j,⟨hd,hdM,hj,?_⟩,?_,?_⟩
  · intro t _
    have ht : (mu c ^ (t*(M c / d)))^d = 1 := by
      rw [← pow_mul,Nat.mul_assoc,Nat.div_mul_cancel hdM,Nat.mul_comm,pow_mul,
        (mu_prim c).pow_eq_one,one_pow]
    obtain ⟨k,hk,hkp,h⟩ := allw _ ht
    rw [← pow_add] at h
    rwa [(mu_prim c).pow_inj (Nat.mod_lt _ (mp c)) hk ((mu_mod c _).trans h)]
  · rw [← hx',hjx,mul_pow,node,mu_mod,Nat.mul_comm d j,pow_mul]
  · rw [pow_mul standardRoot]
    rw [hjx,mul_pow,hsg] at hB
    push_cast at hB
    apply mul_left_cancel₀ (pow_ne_zero (2*r) (rad_nz c))
    change radius c ^ (2*r) * (mu c ^ j) ^ (2*r) = _
    rw [hB,pow_mul (radius c),radius_square,mul_comm]

#print axioms fibre

theorem reindex {n m : ℕ} (F : ℂ → ℂ) (X : Fin n → ℂ) (Y : Fin m → ℂ)
    (hi : Function.Injective X) (hj : Function.Injective Y)
    (h : ∀ i, F (X i) ≠ 0 → ∃ j, Y j = X i)
    (g : ∀ j, F (Y j) ≠ 0 → ∃ i, X i = Y j) :
    ∑ i, F (X i) = ∑ j, F (Y j) := by
  classical
  choose idx hidx using h
  refine Finset.sum_bij_ne_zero (fun i _ hn => idx i hn)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ hn k _ hk he
    exact hi ((hidx i hn).symm.trans ((congrArg Y he).trans (hidx k hk)))
  · intro j _ hn
    obtain ⟨i,hi'⟩ := g j hn
    have he : F (X i) ≠ 0 := by rw [hi']; exact hn
    exact ⟨i,Finset.mem_univ _,he,hj ((hidx i he).trans hi')⟩
  · intro i _ hn
    rw [hidx]

open scoped Classical in
def weight (N : ℕ) (A : ℕ → ℚ) (B : ℚ) (y : ℂ) :=
  if y^N = (B:ℂ) then rawWeight N A y⁻¹ else 0

open scoped Classical in
def delta (N : ℕ) (B : ℚ) (y : ℂ) :=
  if y^N = (B:ℂ) then 1-y⁻¹ else 1

theorem active {y : ℂ} (h : weight N A B y ≠ 0) :
    y^N = (B:ℂ) ∧ rawWeight N A y⁻¹ ≠ 0 := by
  classical
  unfold weight at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem repr_powers (N : ℕ) (A : ℕ → ℚ) (y : ℂ) :
    rawWeight N A y⁻¹ ∈ powersOf y := by
  simp only [rawWeight,inv_inv]
  apply Submodule.sum_mem
  intro i _
  rw [← Rat.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem log_identity (hs : PositivePhase) (hn : 0 < N) (hr : 0 < r) (he : d*N = 2*r)
    (hB : 1 < |B|) (hb : |B| = radix c ^ r) (hsg : B = (-1 : ℚ)^e * radix c ^ r)
    (hx : realValue a b ≠ 0) (ha : HasSum (term 1 B N A) (realValue a b * Real.pi)) :
    (∑ i : Fin (M c), weight N A B (node c d i.val) * Complex.log (delta N B (node c d i.val))) =
      target a b * (Real.pi * Complex.I) := by
  classical
  have hne : (B:ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mp (by linarith : 0 < |B|))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at ht
    exact inv_ne_zero hne ht.symm
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hn.ne'
  let Y := fun j : Fin N => (t * z^j.val)⁻¹
  let F := fun y : ℂ => weight N A B y * Complex.log (delta N B y)
  have hY (j : Fin N) : Y j ^ N = (B:ℂ) := by
    unfold Y
    rw [inv_pow,mul_pow,ht,← pow_mul,Nat.mul_comm,pow_mul,
      hz.pow_eq_one,one_pow,mul_one,inv_inv]
  have hinj : Function.Injective Y := by
    intro i j h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_left_cancel₀ ht0 (inv_injective h)))
  have h1 (i : Fin (M c)) (h : F (node c d i.val) ≠ 0) : ∃ j, Y j = node c d i.val := by
    have : NeZero N := ⟨hn.ne'⟩
    have hy := (active (left_ne_zero_of_mul h)).1
    have hp : ((node c d i.val)⁻¹ / t)^N = 1 := by
      rw [div_pow,inv_pow,hy,ht,div_self (inv_ne_zero hne)]
    obtain ⟨j,hj,heq⟩ := hz.eq_pow_of_pow_eq_one hp
    refine ⟨⟨j,hj⟩,?_⟩
    change (t * z^j)⁻¹ = _
    rw [heq,mul_div_cancel₀ _ ht0,inv_inv]
  have h2 (j : Fin N) (h : F (Y j) ≠ 0) : ∃ i : Fin (M c), node c d i.val = Y j := by
    obtain ⟨k,_,hk,_⟩ := fibre hs hn hr he hb hsg hx ha (Y j) (hY j)
      (active (left_ne_zero_of_mul h)).2
    exact ⟨⟨_,Nat.mod_lt _ (mp c)⟩,hk.symm⟩
  refine (reindex F _ Y (node_inj c d) hinj h1 h2).trans ?_
  refine Eq.trans ?_ ((raw_log_iff hn hB hz ht A a b).mp ha)
  apply Finset.sum_congr rfl
  intro i _
  unfold F weight delta
  rw [ite_eq_left (hY i),ite_eq_left (hY i)]
  simp [Y]

theorem build (hs : PositivePhase) (hn : 0 < N) (hr : 0 < r) (he : d*N = 2*r)
    (hb : |B| = radix c ^ r) (hx : realValue a b ≠ 0)
    (ha : HasSum (term 1 B N A) (realValue a b * Real.pi)) :
    ∃ g : CoreData c N B a b r, g.d = d ∧
      ∀ i : ℕ, (g.w i : ℂ) = weight N A B (node c d i) := by
  classical
  have hB : 1 < |B| := by
    rw [hb]
    exact one_lt_pow₀ (by cases c <;> norm_num [radix]) hr.ne'
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; omega)
  obtain ⟨e,hsg⟩ : ∃ e : ℕ, B = (-1:ℚ)^e * radix c ^ r := by
    rcases le_total 0 B with h|h
    · exact ⟨0,by rw [← hb,abs_of_nonneg h,pow_zero,one_mul]⟩
    · exact ⟨1,by rw [← hb,abs_of_nonpos h,pow_one,neg_one_mul,neg_neg]⟩
  have alg (y : ℂ) (hy : y^N = (B:ℂ)) : IsAlgebraic ℚ y := by
    apply IsAlgebraic.of_pow hn
    rw [hy]
    exact grid_rat B
  have hw (y : ℂ) : weight N A B y ∈ algebraicField := by
    unfold weight
    split
    · rename_i hy
      simp only [rawWeight,inv_inv]
      apply Subfield.sum_mem
      intro j _
      exact (grid_rat _).mul ((alg y hy).pow _)
    · exact algebraicField.zero_mem
  have hdel (y : ℂ) : delta N B y ≠ 0 ∧ IsAlgebraic ℚ (delta N B y) := by
    unfold delta
    split
    · rename_i hy
      refine ⟨?_,isAlgebraic_one.sub (alg y hy).inv⟩
      intro hz
      have hy1 : y = 1 := inv_eq_one.mp (sub_eq_zero.mp hz).symm
      rw [hy1,one_pow] at hy
      have h : B = 1 := by exact_mod_cast hy.symm
      rw [h,abs_one] at hB
      exact (lt_irrefl _ hB)
    · exact ⟨one_ne_zero,isAlgebraic_one⟩
  have hv : realValue a b ∈ W N B := mem_W.mpr ⟨⟨a,b,rfl⟩,A,ha⟩
  have out : realValue a b ∈ W (2*r) B :=
    W_mono hn ⟨1,d,by decide,hd,(pow_one B).symm,by rw [one_mul,he]⟩ hv
  refine ⟨⟨d,1,e,hr,by decide,by rw [mul_one,he],hsg,out,algebraicField,fun x => x.property,
    fun i => ⟨_,hw (node c d i)⟩,⟨_,grid_target a b⟩,rfl,fun i => delta N B (node c d i.val),
    fun i => (hdel _).1,fun i => (hdel _).2,log_identity hs hn hr he hB hb hsg hx ha,
    ?_⟩,rfl,fun _ => rfl⟩
  intro i hi
  change weight N A B (node c d i.val) ≠ 0 at hi
  obtain ⟨hy,hrw⟩ := active hi
  obtain ⟨j,hj,hy',hsg'⟩ := fibre hs hn hr he hb hsg hx ha _ hy hrw
  have i_eq : (⟨d*j % M c,Nat.mod_lt _ (mp c)⟩ : Fin (M c)) = i :=
    node_inj c d hy'.symm
  refine ⟨j,hj,congrArg Fin.val i_eq,hsg',?_,?_⟩
  · rw [delta,ite_eq_left hy,hy',node_eq]
  · change weight N A B (node c d i.val) ∈ _
    rw [weight,ite_eq_left hy,hy',node_eq]
    exact repr_powers _ _ _

#print axioms log_identity
#print axioms build

end Compression
end BBP.Plane
end

-- Coherence.lean
/-!
# One polynomial on the normalized grid

At length 2r the ratio x^(2r)/B is a 120th root of unity for every
embedded grid point. Its geometric average selects exactly the signed
grid. Multiplication by this rational polynomial therefore supplies the
common polynomial required by the argument at radix 3/2, even when
the signed grid omits some of the ambient positions.
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform

def gridGate (N : ℕ) (B : ℚ) : Polynomial ℚ :=
  Polynomial.C ((120 : ℚ)⁻¹) * ∑ i ∈ Finset.range 120,
    (Polynomial.X^N * Polynomial.C (B⁻¹))^i

private theorem gate_average {u : ℂ} (h : u^120 = 1) :
    (120 : ℂ)⁻¹ * (∑ i ∈ Finset.range 120, u^i) = if u = 1 then 1 else 0 := by
  by_cases he : u = 1
  · rw [ite_eq_left he,he]
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    norm_num
  · have hz : (∑ i ∈ Finset.range 120, u^i) = 0 := by
      apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range 120, u^i) * (u-1) = 0 by
        rw [geom_sum_mul,h,sub_self])).resolve_right (sub_ne_zero.mpr he)
    rw [ite_eq_right he,hz,mul_zero]

variable {c : Radix} {N r : ℕ} {B a b : ℚ}

theorem gridGate_eval (g : CoreData c N B a b r) (he : N = 2*r) (j : ℕ) :
    Polynomial.aeval (point standardRoot c 1 j) (gridGate N B) =
      if (point standardRoot c 1 j)^N = (B : ℂ) then 1 else 0 := by
  let x := point standardRoot c 1 j
  have hc : 0 < radix c := by cases c <;> norm_num [radix]
  have hb : B ≠ 0 := by
    rw [g.sign_eq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc.ne')
  have hB : (B : ℂ) ≠ 0 := by exact_mod_cast hb
  have hsign : (B : ℂ)^120 = ((radix c : ℂ)^r)^120 := by
    rw [g.sign_eq,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_pow,
      mul_pow,← pow_mul (-1:ℂ),Nat.mul_comm g.e 120,pow_mul]
    norm_num
  have hroot : ((standardRoot^(120 / M c * j * 1))^(2*r))^120 = 1 := by
    calc
      _ = (standardRoot^120)^((120 / M c * j * 1)*(2*r)) := by
        rw [← pow_mul,← pow_mul,← pow_mul]
        congr 1
        ring
      _ = 1 := by rw [CoreData.primitive_root.pow_eq_one,one_pow]
  have hx : (x^N)^120 = (B : ℂ)^120 := by
    unfold x
    rw [he,point,pow_one,mul_pow,pow_mul (radius c),radius_square,mul_pow,hroot,mul_one,hsign]
  have hu : (x^N / (B:ℂ))^120 = 1 := by
    rw [div_pow,hx,div_self (pow_ne_zero _ hB)]
  have hpoly : Polynomial.aeval x (gridGate N B) =
      (120:ℂ)⁻¹ * (∑ i ∈ Finset.range 120, (x^N / (B:ℂ))^i) := by
    simp only [gridGate,map_mul,Polynomial.aeval_C,map_sum,map_pow,Polynomial.aeval_X,
      show ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) from fun q => rfl,
      Rat.cast_inv,show ((120 : ℚ) : ℂ) = 120 by norm_num,div_eq_mul_inv]
  change Polynomial.aeval x (gridGate N B) = if x^N = (B:ℂ) then 1 else 0
  rw [hpoly,gate_average hu]
  simp only [div_eq_iff hB,one_mul]

theorem sector_polynomial {A : ℕ → ℚ} (g : CoreData .threeHalves N B a b r)
    (hd : g.d = 1) (he : N = 2*r)
    (hw : ∀ i : ℕ, (g.w i:ℂ) =
      if (point standardRoot .threeHalves 1 i)^N = (B:ℂ) then
        rawWeight N A (point standardRoot .threeHalves 1 i)⁻¹ else 0) :
    Coherent32 (g.nonDyadic (by decide)) := by
  refine ⟨hd,rfl,rawPoly N A * gridGate N B,?_⟩
  intro j _
  change (g.w j : ℂ) = Polynomial.aeval (point standardRoot .threeHalves 1 j)
    (rawPoly N A * gridGate N B)
  rw [hw,map_mul,gridGate_eval g he j,← raw_eval,inv_inv]
  split <;> simp

def SectorLift : Prop :=
  ∀ (r : ℕ) (B a b : ℚ) (A : ℕ → ℚ), 0 < r → |B| = (3/2:ℚ)^r →
    realValue a b ≠ 0 → HasSum (term 1 B (2*r) A) (realValue a b * Real.pi) →
    ∃ g : CoreData .threeHalves (2*r) B a b r, g.d = 1 ∧
    ∀ i : ℕ, (g.w i:ℂ) =
      if (point standardRoot .threeHalves 1 i)^(2*r) = (B:ℂ) then
        rawWeight (2*r) A (point standardRoot .threeHalves 1 i)⁻¹ else 0

theorem sector_line_of_lift (baker : BakerIndependence) (red : SectorLift) :
    orderOne32 = Submodule.span ℚ ({1} : Set ℝ) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨r,hr,B,hB,hx⟩
    by_cases h0 : x = 0
    · subst x
      exact Submodule.zero_mem _
    obtain ⟨⟨a,b,e⟩,A,hA⟩ := mem_W.mp hx
    change x = realValue a b at e
    subst x
    obtain ⟨g,hd,hw⟩ := red r B a b A hr hB h0 hA
    have he := sector_no_surd baker _ (sector_polynomial g hd rfl hw)
    apply Submodule.mem_span_singleton.mpr
    exact ⟨a, by simp [realValue,he,Rat.smul_def]⟩
  · refine Submodule.span_le.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact one_in_sector

theorem sector_bound_of_lift (baker : BakerIndependence) (red : SectorLift) :
    SectorBound := by
  unfold SectorBound
  rw [sector_line_of_lift baker red]
  exact ⟨inferInstance, le_of_eq (finrank_span_singleton (K := ℚ) (one_ne_zero : (1:ℝ) ≠ 0))⟩

#print axioms gridGate_eval
#print axioms sector_polynomial
#print axioms sector_line_of_lift
#print axioms sector_bound_of_lift
end BBP.Plane
end

-- OrbitRelations.lean
/-!
# Multiplicative certificates for the positive grids

The first certificate is attached to any specified active endpoint.
It may come from a zero relation. The second is attached to a nonzero
target and is antisymmetric under conjugation. Its nonempty support
contains no real endpoint. Both are obtained from the actual series.
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform
open scoped ComplexConjugate

def Allowed (c : Radix) (x : ℂ) : Prop :=
  ∃ j < M c, j ∈ phases c ∧ x = radius c * standardRoot ^ (120 / M c * j)

def RelationSupport (c : ℚ) (m : ℕ) (P : ℂ → Prop) : Prop :=
  ∀ X : Fin (2*m) → ℂ, Function.Injective X → (∀ i, X i ^ (2*m) = (c:ℂ)^m) →
    ∀ (e : Fin (2*m) → ℤ) (k : ℤ),
      (∏ i, (1 - (X i)⁻¹) ^ (e i)) = (-1 : ℂ)^k → ∀ i, e i ≠ 0 → P (X i)

def PositiveRelations : Prop :=
  ∀ (c : Radix) (m : ℕ), 0 < m → RelationSupport (radix c) m (Allowed c)

/-- An arbitrary coordinate of the field of weights, on a grid
starting at any chosen root x. The same integer d is used on the
coefficients and the target. -/
theorem grid_integer_coordinate (baker : BakerIndependence)
    {B a b : ℚ} {N : ℕ} {A : ℕ → ℚ} (hB : 1 < |B|) (hn : 0 < N)
    (ha : HasSum (term 1 B N A) (realValue a b * Real.pi))
    {x : ℂ} (hx : x^N = (B:ℂ)) (F : ℂ →ₗ[ℚ] ℚ) :
    ∃ X : Fin N → ℂ, Function.Injective X ∧ (∀ i, X i ^ N = (B:ℂ)) ∧
      X ⟨0,hn⟩ = x ∧ ∃ (d : ℕ) (e : Fin N → ℤ) (k : ℤ), 0 < d ∧
      (∀ i, (e i : ℚ) = (d:ℚ) * F (rawWeight N A (X i)⁻¹)) ∧
      (k:ℚ) = (d:ℚ) * F (target a b) ∧
      (∑ i, (e i:ℂ)*Complex.log (1-(X i)⁻¹)) = (k:ℂ)*(Real.pi*Complex.I) ∧
      (∏ i, (1 - (X i)⁻¹) ^ (e i)) = (-1 : ℂ)^k := by
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hn.ne'
  have ht : (x⁻¹)^N = (B:ℂ)⁻¹ := by rw [inv_pow,hx]
  have hx0 := grid_inside hn hB hz ht
  let X : Fin N → ℂ := fun i => (x⁻¹ * z^i.val)⁻¹
  have hinv (i : Fin N) : (X i)⁻¹ = x⁻¹ * z^i.val := inv_inv _
  have hp (i : Fin N) : X i ^ N = (B:ℂ) := by
    unfold X
    rw [inv_pow,mul_pow,ht,← pow_mul,Nat.mul_comm i.val N,pow_mul,hz.pow_eq_one,
      one_pow,mul_one,inv_inv]
  have hi : Function.Injective X := by
    intro i j he
    apply Fin.ext
    apply hz.pow_inj i.isLt j.isLt
    exact mul_left_cancel₀ hx0.1 (inv_injective he)
  have halg (i : Fin N) : IsAlgebraic ℚ ((X i)⁻¹) := by
    apply IsAlgebraic.of_pow hn
    rw [inv_pow,hp]
    exact (grid_rat B).inv
  have hw (i : Fin N) : rawWeight N A (X i)⁻¹ ∈ algebraicField := by
    apply Subfield.sum_mem
    intro r _
    exact (grid_rat _).mul ((halg i).inv.pow _)
  have hne (i : Fin N) : 1 - (X i)⁻¹ ≠ 0 := by
    rw [hinv]
    have h := hx0.2 i.val
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  let incl : algebraicField →ₗ[ℚ] ℂ :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by intro q x; simp [Algebra.smul_def] }
  have heq : (∑ i, rawWeight N A (X i)⁻¹ * Complex.log (1-(X i)⁻¹)) =
      target a b * (Real.pi*Complex.I) := by
    simp only [hinv]
    exact (raw_log_iff hn hB hz ht A a b).mp ha
  obtain ⟨d,hd,e,k,he,hk,hl,hm⟩ :=
    integer_coordinate (K := algebraicField) baker (fun y => y.property)
      (fun i : Fin N => 1-(X i)⁻¹) hne (fun i => isAlgebraic_one.sub (halg i))
      (fun i => ⟨_,hw i⟩) ⟨_,grid_target a b⟩ (F.comp incl) heq
  exact ⟨X,hi,hp,by simp [X],d,e,k,hd,he,hk,hl,hm⟩

private theorem rel_base {c : ℚ} {m : ℕ} (hc : 1 < c) (hm : 0 < m) :
    1 < |c^m| := by
  have h := one_lt_pow₀ hc hm.ne'
  rwa [abs_of_pos (lt_trans zero_lt_one h)]

theorem positive_relation (baker : BakerIndependence) {c : ℚ} {m : ℕ}
    (hc : 1 < c) (hm : 0 < m) {a b : ℚ} {A : ℕ → ℚ}
    (ha : HasSum (term 1 (c^m) (2*m) A) (realValue a b * Real.pi))
    {x : ℂ} (hx : x^(2*m) = (c:ℂ)^m) (hw : rawWeight (2*m) A x⁻¹ ≠ 0) :
    ∃ X : Fin (2*m) → ℂ, Function.Injective X ∧ (∀ i, X i ^ (2*m) = (c:ℂ)^m) ∧
      ∃ (e : Fin (2*m) → ℤ) (k : ℤ),
        (∏ i, (1-(X i)⁻¹) ^ (e i)) = (-1 : ℂ)^k ∧ ∃ i, X i = x ∧ e i ≠ 0 := by
  let basis := Module.Basis.ofVectorSpace ℚ ℂ
  have hn : ∃ j, basis.coord j (rawWeight (2*m) A x⁻¹) ≠ 0 := by
    by_contra! h
    apply hw
    apply basis.repr.injective
    rw [map_zero]
    ext j
    exact h j
  obtain ⟨j,hj⟩ := hn
  have hp := Nat.mul_pos (by decide : 0 < 2) hm
  obtain ⟨X,hi,he,h0,d,e,k,hd,hq,_,_,hprod⟩ :=
    grid_integer_coordinate baker (rel_base hc hm) hp ha (x := x)
      (by rw [Rat.cast_pow,hx]) (basis.coord j)
  refine ⟨X,hi,fun i => (he i).trans (Rat.cast_pow _ _),e,k,hprod,⟨0,hp⟩,h0,?_⟩
  have h := hq ⟨0,hp⟩
  rw [h0] at h
  intro hz
  rw [hz,Int.cast_zero] at h
  exact mul_ne_zero (by exact_mod_cast hd.ne') hj h.symm

theorem phase_at_of_relationSupport (baker : BakerIndependence)
    {c : ℚ} {P : ℂ → Prop} {m : ℕ} (hc : 1 < c) (hm : 0 < m)
    (h : RelationSupport c m P) {a b : ℚ} {A : ℕ → ℚ}
    (ha : HasSum (term 1 (c^m) (2*m) A) (realValue a b * Real.pi))
    {x : ℂ} (hx : x^(2*m) = (c:ℂ)^m) (hw : rawWeight (2*m) A x⁻¹ ≠ 0) :
    P x := by
  obtain ⟨X,hi,he,e,k,hp,i,hx',hne⟩ := positive_relation baker hc hm ha hx hw
  rw [← hx']
  exact h X hi he e k hp i hne

theorem positivePhase_of_relations (baker : BakerIndependence)
    (h : PositiveRelations) : PositivePhase := by
  intro c m A a b hm _ ha x hx hw
  have hc : 1 < radix c := by cases c <;> norm_num [radix]
  exact phase_at_of_relationSupport baker hc hm (h c m hm) ha hx hw

/-- Nonzero targets supply a relation supported on nonreal points.
The lift k in the logarithmic equation is also nonzero. -/
theorem positive_relation_exists (baker : BakerIndependence)
    {c : ℚ} {m : ℕ} (hc : 1 < c) (hm : 0 < m)
    {a b : ℚ} {A : ℕ → ℚ} (hn : realValue a b ≠ 0)
    (ha : HasSum (term 1 (c^m) (2*m) A) (realValue a b * Real.pi)) :
    ∃ X : Fin (2*m) → ℂ, Function.Injective X ∧ (∀ i, X i ^ (2*m) = (c:ℂ)^m) ∧
      ∃ (e : Fin (2*m) → ℤ) (k : ℤ), k ≠ 0 ∧
        (∑ i, (e i:ℂ)*Complex.log (1-(X i)⁻¹)) = (k:ℂ)*(Real.pi*Complex.I) ∧
        (∏ i, (1-(X i)⁻¹) ^ (e i)) = (-1 : ℂ)^k ∧
        (∀ i j, conj (X i) = X j → e j = -e i) ∧
        (∀ i, e i ≠ 0 → conj (X i) ≠ X i) ∧ ∃ i, e i ≠ 0 := by
  obtain ⟨F,hf,hconj⟩ := imaginary_test hn
  have hp := Nat.mul_pos (by decide : 0 < 2) hm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((c^m:ℚ):ℂ) hp
  obtain ⟨X,hi,he,_,d,e,k,hd,hq,hk,hl,hprod⟩ :=
    grid_integer_coordinate baker (rel_base hc hm) hp ha hx F
  have hk' : k ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hk
    exact mul_ne_zero (by exact_mod_cast hd.ne') hf hk.symm
  have hcj (i j : Fin (2*m)) (h : conj (X i) = X j) : e j = -e i := by
    have hh : (e j : ℚ) = -(e i : ℚ) := by
      rw [hq,hq,← h,← map_inv₀,raw_conj,hconj,mul_neg]
    exact_mod_cast hh
  refine ⟨X,hi,fun i => (he i).trans (Rat.cast_pow _ _),e,k,hk',hl,hprod,hcj,?_,?_⟩
  · intro i hne h
    have eq := hcj i i h
    omega
  · by_contra! hz
    simp only [hz,Int.cast_zero,zero_mul,Finset.sum_const_zero] at hl
    exact mul_ne_zero (by exact_mod_cast hk') (mul_ne_zero
      (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) hl.symm

#print axioms grid_integer_coordinate
#print axioms positive_relation
#print axioms phase_at_of_relationSupport
#print axioms positivePhase_of_relations
#print axioms positive_relation_exists
/-- In a multiplicative relation a nonzero exponent cannot be the
only active factor reducing to zero. The proof clears negative powers
before applying the reduction map. -/
theorem no_single_residue {ι R K : Type} [Fintype ι] [CommRing R] [CommRing K] [IsDomain K]
    (σ : R →+* ℂ) (hinj : Function.Injective σ) (π : R →+* K)
    (u v : ι → R) (hu : ∀ i, σ (u i) ≠ 0) (hv : ∀ i, π (v i) ≠ 0)
    {e : ι → ℤ} {k : ℤ}
    (h : (∏ i, (σ (u i) / σ (v i)) ^ e i) = (-1 : ℂ)^k)
    (j : ι) (hj : π (u j) = 0)
    (alone : ∀ i, e i ≠ 0 → π (u i) = 0 → i = j) : e j = 0 := by
  classical
  have hv' (i : ι) : σ (v i) ≠ 0 := by
    intro he
    have hz := hinj (he.trans (map_zero σ).symm)
    exact hv i (by rw [hz,map_zero])
  let A (i : ι) := if 0 ≤ e i then u i ^ (e i).natAbs else v i ^ (e i).natAbs
  let B (i : ι) := if 0 ≤ e i then v i ^ (e i).natAbs else u i ^ (e i).natAbs
  have hAB (i : ι) : σ (A i) = (σ (u i) / σ (v i)) ^ e i * σ (B i) := by
    unfold A B
    cases e i with
    | ofNat n =>
      simp [div_pow,hv' i]
    | negSucc n =>
      simp [zpow_negSucc,div_pow,inv_div,hu i]
  have hp : σ (∏ i, A i) = (-1:ℂ)^k * σ (∏ i, B i) := by
    simp only [map_prod,hAB,Finset.prod_mul_distrib,h]
  have he : (∏ i, A i)^2 = (∏ i, B i)^2 := by
    apply hinj
    have hs : ((-1:ℂ)^k)^2 = 1 := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
      norm_num
    rw [map_pow,map_pow,hp,mul_pow,hs,one_mul]
  have he' := congrArg π he
  simp only [map_pow,map_prod] at he'
  have good (i : ι) (hi : i ≠ j) : π (A i) ≠ 0 ∧ π (B i) ≠ 0 := by
    by_cases hz : e i = 0
    · simp [A,B,hz]
    have hnu : π (u i) ≠ 0 := fun hh => hi (alone i hz hh)
    unfold A B
    split_ifs <;> simp only [map_pow] <;> exact
      ⟨pow_ne_zero _ (by first | exact hnu | exact hv i),
       pow_ne_zero _ (by first | exact hnu | exact hv i)⟩
  by_contra hne
  have hpos : (e j).natAbs ≠ 0 := (Int.natAbs_pos.mpr hne).ne'
  by_cases hx : 0 ≤ e j
  · have ha : π (A j) = 0 := by unfold A; rw [ite_eq_left hx,map_pow,hj,zero_pow hpos]
    have hb : (∏ i, π (B i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i _
      by_cases hi : i = j
      · subst i
        unfold B; rw [ite_eq_left hx,map_pow]
        exact pow_ne_zero _ (hv j)
      exact (good i hi).2
    rw [Finset.prod_eq_zero (f := fun i => π (A i)) (Finset.mem_univ j) ha,zero_pow (by decide : 2 ≠ 0)] at he'
    exact pow_ne_zero 2 hb he'.symm
  · have hb : π (B j) = 0 := by unfold B; rw [ite_eq_right hx,map_pow,hj,zero_pow hpos]
    have ha : (∏ i, π (A i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i _
      by_cases hi : i = j
      · subst i
        unfold A; rw [ite_eq_right hx,map_pow]
        exact pow_ne_zero _ (hv j)
      exact (good i hi).1
    rw [Finset.prod_eq_zero (f := fun i => π (B i)) (Finset.mem_univ j) hb,zero_pow (by decide : 2 ≠ 0)] at he'
    exact pow_ne_zero 2 ha he'

#print axioms no_single_residue

/-- Reduction is injective on a fixed nonzero power fibre away
from the residue characteristics dividing its degree. -/
theorem power_fibre {R K : Type} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]
    (π : R →+* K) {a b : R} {d : ℕ} (hd : (d:K) ≠ 0)
    (hb : π b ≠ 0) (he : a^d = b^d) (hr : π a = π b) : a = b := by
  let S := ∑ i ∈ Finset.range d, a^i * b^(d-1-i)
  have hs : π S = (d:K) * (π b)^(d-1) := by
    unfold S
    rw [map_sum]
    calc
      _ = ∑ _i ∈ Finset.range d, (π b)^(d-1) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hlt := Finset.mem_range.mp hi
        rw [map_mul,map_pow,map_pow,hr,← pow_add,show i+(d-1-i) = d-1 by omega]
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hn : S ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hs
    exact mul_ne_zero hd (pow_ne_zero _ hb) hs.symm
  have h : S * (a-b) = 0 := by
    unfold S
    rw [geom_sum₂_mul,he,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

/-- For an active maximal order n, the residue of U/V cannot
have order n at any place where V times that endpoint reduces to V.
Orders here belong to the *squared* phase. The separate condition
2n ≠ 0 in K is needed to distinguish the two signs. -/
theorem no_maximal_hit {ι R K : Type} [Fintype ι] [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]
    (σ : R →+* ℂ) (hinj : Function.Injective σ) (π : R →+* K)
    {U V : ℕ} {X : ι → ℂ} (hi : Function.Injective X)
    (Y : ι → R) (hy : ∀ i, σ (Y i) = (V:ℂ)*X i)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (hp : ∀ i, Y i^(2*n i) = ((U:R)*V)^n i)
    (hu : (U:K) ≠ 0) (hv : (V:K) ≠ 0)
    (hn1 : ∀ i, X i ≠ 1)
    {e : ι → ℤ} {k : ℤ}
    (h : (∏ i, (1 - (X i)⁻¹) ^ e i) = (-1 : ℂ)^k)
    (j : ι) (hj : e j ≠ 0)
    (hmax : ∀ i, e i ≠ 0 → n j ∣ n i → n i = n j)
    (hord : ∀ m : ℕ, (U:K)^m = (V:K)^m → n j ∣ m) (hd : ((2*n j:ℕ):K) ≠ 0) :
    π (Y j) ≠ (V:K) := by
  intro hit
  have hVc : (V:ℂ) ≠ 0 := by
    have hV : V ≠ 0 := by intro he; rw [he,Nat.cast_zero] at hv; exact hv rfl
    exact_mod_cast hV
  have hy' (i : ι) : π (Y i)^(2*n i) = ((U:K)*V)^n i := by
    simpa only [map_pow,map_mul,map_natCast] using congrArg π (hp i)
  have hyv (i : ι) : π (Y i) ≠ 0 := by
    intro hh
    have hi' := hy' i
    rw [hh,zero_pow (Nat.mul_pos (by decide) (hn i)).ne'] at hi'
    exact pow_ne_zero _ (mul_ne_zero hu hv) hi'.symm
  have hxu (i : ι) : σ (Y i-(V:R)) ≠ 0 := by
    rw [map_sub,hy,map_natCast,sub_ne_zero]
    intro he
    exact hn1 i (mul_left_cancel₀ hVc (he.trans (mul_one _).symm))
  have hre : (∏ i, (σ (Y i-(V:R)) / σ (Y i)) ^ e i) = (-1 : ℂ)^k := by
    refine Eq.trans ?_ h
    refine Finset.prod_congr rfl ?_
    intro i _
    have hi' : X i ≠ 0 := by
      intro hz
      have hg : Y i = 0 := hinj (by rw [hy,hz,mul_zero,map_zero])
      exact hyv i (by rw [hg,map_zero])
    rw [map_sub,hy,map_natCast]
    congr 1
    field_simp
  apply hj
  apply no_single_residue σ hinj π (fun i => Y i-(V:R)) Y hxu hyv hre j
    (by rw [map_sub,map_natCast,hit,sub_self])
  intro i hei hzero
  rw [map_sub,map_natCast,sub_eq_zero] at hzero
  have div : n j ∣ n i := by
    apply hord
    have hi' := hy' i
    rw [hzero,show 2*n i = n i*2 by ring,pow_mul,sq,mul_pow] at hi'
    exact mul_right_cancel₀ (pow_ne_zero _ hv) hi'.symm
  have hni := hmax i hei div
  have hp' := hp i
  rw [hni,← hp j] at hp'
  have he := power_fibre π hd (hyv j) hp' (hzero.trans hit.symm)
  apply hi
  apply mul_left_cancel₀ hVc
  rw [← hy,← hy,he]

#print axioms power_fibre
#print axioms no_maximal_hit

/-- If p has no earlier power coincidence, its characteristic
is prime to twice the order. In particular p cannot be two. -/
private theorem maximal_mod {U V r p : ℕ} (hp : p.Prime) (hr : 3 ≤ r)
    (hc : U.Coprime V) (hpr : (p:ℤ) ∣ (U:ℤ)^r - (V:ℤ)^r)
    (hsmall : ¬ ∃ m : ℕ, 0 < m ∧ m < r ∧ (p:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m)
    {K : Type} [CommRing K] [IsDomain K]
    (hk : ∀ z : ℤ, (z:K) = 0 ↔ (p:ℤ) ∣ z) :
    (U:K) ≠ 0 ∧ (V:K) ≠ 0 ∧ ((2*r:ℕ):K) ≠ 0 ∧
    ∀ m : ℕ, (U:K)^m = (V:K)^m → r ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  have he (m : ℕ) : (p:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m ↔
      (U:ZMod p)^m = (V:ZMod p)^m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  have heq := (he r).mp hpr
  have nz (hu : (U:ZMod p) = 0) (hv : (V:ZMod p) = 0) : False := by
    have h := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff U p).mp hu)
      ((ZMod.natCast_eq_zero_iff V p).mp hv)
    rw [hc.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have hu : (U:ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at heq
    exact pow_ne_zero r (nz h) heq.symm
  have hv : (V:ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at heq
    exact pow_ne_zero r hu heq
  let x : ZMod p := (U:ZMod p) / V
  have test (m : ℕ) : x^m = 1 ↔ (p:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m := by
    unfold x
    rw [div_pow,div_eq_iff (pow_ne_zero _ hv),one_mul,he]
  have hd := orderOf_dvd_of_pow_eq_one ((test r).mpr hpr)
  have hf := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
    (show x ≠ 0 from div_ne_zero hu hv))
  have hx : orderOf x = r := by
    have hpos : 0 < orderOf x := Nat.pos_of_ne_zero (by
      intro h
      rw [h,zero_dvd_iff] at hd
      omega)
    refine le_antisymm (Nat.le_of_dvd (by omega) hd) (le_of_not_gt ?_)
    exact fun h => hsmall ⟨_,hpos,h,(test _).mp (pow_orderOf_eq_one x)⟩
  have hp' := hp.two_le
  rw [hx] at hf
  have hlt := Nat.le_of_dvd (by omega) hf
  have tr (a : ℕ) : (a:K) = 0 ↔ p ∣ a := by
    rw [← Int.cast_natCast,hk]
    constructor <;> intro h <;> exact_mod_cast h
  refine ⟨fun h => hu ((ZMod.natCast_eq_zero_iff U p).mpr ((tr _).mp h)),
          fun h => hv ((ZMod.natCast_eq_zero_iff V p).mpr ((tr _).mp h)),?_,?_⟩
  · intro h
    rcases hp.dvd_mul.mp ((tr _).mp h) with h'|h'
    · have := Nat.le_of_dvd (by decide) h'
      omega
    · have := Nat.le_of_dvd (by omega) h'
      omega
  intro m hm
  rw [← hx]
  apply orderOf_dvd_of_pow_eq_one
  rw [test,← hk]
  push_cast
  exact sub_eq_zero.mpr hm

open Polynomial in
private theorem residue_ideal {R : Type} [CommRing R] [Algebra.IsIntegral ℤ R]
    (σ : R →ₐ[ℤ] ℂ) {β : ℂ} {V p : ℕ} (Y : R) (hy : σ Y = (V:ℂ) * β)
    (F : OrbitFactor β) (hp : p.Prime) (ht : p ∣ F.T) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Y - V ∈ Q ∧
      ∀ z : ℤ, (z:R) ∈ Q ↔ (p:ℤ) ∣ z := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : Subalgebra ℤ R := (aeval Y).range
  have hker (P : Polynomial ℤ) (hP : aeval Y P = 0) : aeval (V:ZMod p) P = 0 := by
    have hroot : aeval β (P.comp (C (V:ℤ)*X)) = 0 := by
      rw [aeval_comp,map_mul,aeval_C,aeval_X,map_natCast,← hy,aeval_algHom_apply,hP,map_zero]
    have hd : F.poly.eval 1 ∣ P.eval V := by
      have h : F.poly.eval 1 ∣ (P.comp (C (V:ℤ)*X)).eval 1 :=
        _root_.map_dvd (evalRingHom 1) (F.dvd_of_root hroot)
      simpa [eval_comp] using h
    have hpt : (p:ℤ) ∣ F.poly.eval 1 := by
      have hh : (p:ℤ) ∣ (F.T:ℤ) := by exact_mod_cast ht
      rw [OrbitFactor.T,Int.natCast_natAbs,dvd_abs] at hh
      exact hh
    have hz : ((P.eval V:ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hpt.trans hd
    have eval_cast (Q : Polynomial ℤ) : aeval (V:ZMod p) Q = ((Q.eval V:ℤ) : ZMod p) := by
      induction Q using Polynomial.induction_on' with
      | add A B hA hB => rw [map_add,hA,hB,eval_add,Int.cast_add]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    exact (eval_cast P).trans hz
  have aux (A B : Polynomial ℤ) (h : aeval Y A = aeval Y B) :
      aeval (V:ZMod p) A = aeval (V:ZMod p) B := by
    have h' := hker (A - B) (by rw [map_sub,h,sub_self])
    rwa [map_sub,sub_eq_zero] at h'
  choose P hP using fun x : S => show ∃ P : Polynomial ℤ, aeval Y P = (x:R) from x.property
  let f : S →+* ZMod p :=
    { toFun := fun x => aeval (V:ZMod p) (P x)
      map_one' := by
        rw [aux _ 1 (by rw [hP,map_one]; rfl),map_one]
      map_zero' := by
        rw [aux _ 0 (by rw [hP,map_zero]; rfl),map_zero]
      map_add' := by
        intro x y
        rw [aux _ (P x+P y) (by rw [hP,map_add,hP,hP]; rfl),map_add]
      map_mul' := by
        intro x y
        rw [aux _ (P x*P y) (by rw [hP,map_mul,hP,hP]; rfl),map_mul] }
  let y : S := ⟨Y, X, aeval_X Y⟩
  have hfy : f y = V := (aux (P y) X ((hP y).trans (aeval_X Y).symm)).trans (aeval_X _)
  let I := RingHom.ker f
  have : I.IsPrime := RingHom.ker_isPrime f
  have : Algebra.IsIntegral S R := Algebra.IsIntegral.tower_top ℤ
  obtain ⟨Q,_,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal R)
    (by
      intro x hx
      have hx' : (x:R) = 0 := hx
      have h : x = 0 := Subtype.ext hx'
      exact h.symm ▸ I.zero_mem)
  have hl (x : S) : (x:R) ∈ Q ↔ f x = 0 := by
    change x ∈ Ideal.under S Q ↔ _
    rw [he]
    rfl
  refine ⟨Q,hQ,?_,?_⟩
  · exact (hl (y - V)).mpr (by rw [map_sub,hfy,map_natCast,sub_self])
  · intro z
    change ((z:S):R) ∈ Q ↔ _
    rw [hl,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- At a maximal active order, every prime of the primitive integral
factor evaluated at one occurs at an earlier power. The use of V X
rather than X keeps all endpoints integral, also for nonintegral bases. -/
theorem earlier_of_maximal {ι : Type} [Fintype ι] {U V : ℕ}
    (hc : U.Coprime V) {X : ι → ℂ} (hi : Function.Injective X)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hz : ∀ i, IsPrimitiveRoot ((V:ℂ)*X i^2 / U) (n i))
    (hu : 0 < U) (hn1 : ∀ i, X i ≠ 1)
    {e : ι → ℤ} {k : ℤ} (h : (∏ i, (1 - (X i)⁻¹) ^ e i) = (-1 : ℂ)^k)
    (j : ι) (hj : e j ≠ 0) (hmax : ∀ i, e i ≠ 0 → n j ∣ n i → n i = n j)
    (hr : 3 ≤ n j) (F : OrbitFactor (X j)) (p : ℕ) (hp : p.Prime) (ht : p ∣ F.T) :
    ∃ m : ℕ, 0 < m ∧ m < n j ∧ (p:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m := by
  by_contra hsmall
  have huc : (U:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have he (i : ι) : (V:ℂ)*X i^2 = U*((V:ℂ)*X i^2 / U) :=
    (mul_div_cancel₀ _ huc).symm
  have hpr : (p:ℤ) ∣ (U:ℤ)^(n j) - (V:ℤ)^(n j) := by
    have hs := (show (p:ℤ) ∣ F.T by exact_mod_cast ht).trans
      (F.orderQuotients hu (he j) (hz j) 1 (n j) (by decide) (by omega) (one_mul _).symm)
    rw [pow_one,pow_one] at hs
    rw [← geom_sum₂_mul]
    exact dvd_mul_of_dvd_left hs _
  have hpow (i : ι) : ((V:ℂ)*X i)^(2*n i) = ((U:ℂ)*V)^n i := by
    rw [pow_mul,show ((V:ℂ)*X i)^2 = (V*X i^2)*V by ring,he i,mul_pow,mul_pow,
      (hz i).pow_eq_one,mul_one,mul_pow]
  let R := integralClosure ℤ ℂ
  let σ : R →ₐ[ℤ] ℂ := R.val
  have hinj : Function.Injective σ := fun _ _ ha => Subtype.ext ha
  have hmem (i : ι) : (V:ℂ)*X i ∈ R := by
    change IsIntegral ℤ ((V:ℂ)*X i)
    apply IsIntegral.of_pow (Nat.mul_pos (by decide : 0 < 2) (hn i))
    rw [hpow]
    rw [← map_natCast (algebraMap ℤ ℂ) U,← map_natCast (algebraMap ℤ ℂ) V,
      ← map_mul,← map_pow]
    exact isIntegral_algebraMap
  let Y : ι → R := fun i => ⟨_,hmem i⟩
  have hy (i : ι) : σ (Y i) = (V:ℂ)*X i := rfl
  have hy' (i : ι) : Y i^(2*n i) = ((U:R)*V)^n i := by
    apply hinj
    rw [map_pow,hy,map_pow,map_mul,map_natCast,map_natCast,hpow]
  obtain ⟨Q,hQ,hyQ,hcQ⟩ := residue_ideal σ (Y j) (hy j) F hp ht
  let π := Ideal.Quotient.mk Q
  have hk (z : ℤ) : (z:R ⧸ Q) = 0 ↔ (p:ℤ) ∣ z := by
    rw [← map_intCast π,Ideal.Quotient.eq_zero_iff_mem,hcQ]
  obtain ⟨hu',hv',hd,hord⟩ := maximal_mod hp hr hc hpr hsmall hk
  apply no_maximal_hit σ.toRingHom hinj π hi Y hy n hn hy' hu' hv' hn1 h j hj hmax hord hd
  have hz' : π (Y j - V) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hyQ
  rwa [map_sub,map_natCast,sub_eq_zero] at hz'

theorem maximal_prime_bound {ι : Type} [Fintype ι] {U V : ℕ}
    (hc : U.Coprime V) {X : ι → ℂ} (hi : Function.Injective X)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hz : ∀ i, IsPrimitiveRoot ((V:ℂ)*X i^2 / U) (n i))
    (hu : 0 < U) (hn1 : ∀ i, X i ≠ 1)
    {e : ι → ℤ} {k : ℤ} (h : (∏ i, (1 - (X i)⁻¹) ^ e i) = (-1 : ℂ)^k)
    (j : ι) (hj : e j ≠ 0) (hmax : ∀ i, e i ≠ 0 → n j ∣ n i → n i = n j)
    (hr : 3 ≤ n j) (F : OrbitFactor (X j)) :
    F.T = 1 ∨ (F.T.Prime ∧ F.T ∣ n j ∧ ¬ F.T ∣ U*V ∧
      ∀ q : ℕ, q.Prime → q ∣ n j → q ≤ F.T) := by
  have he : (V:ℂ)*X j^2 = U*((V:ℂ)*X j^2 / U) :=
    (mul_div_cancel₀ _ (by exact_mod_cast hu.ne')).symm
  exact earlier_prime_bound hr hc (F.orderQuotients hu he (hz j))
    (earlier_of_maximal hc hi n hn hz hu hn1 h j hj hmax hr F)

#print axioms earlier_of_maximal
#print axioms maximal_prime_bound

/-- Every rational prime has a reduction on all complex algebraic integers. -/
theorem reduction_field (p : ℕ) (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p),
      Nonempty (integralClosure ℤ ℂ →+* K) := by
  let R := integralClosure ℤ ℂ
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have : P.IsPrime :=
    (Ideal.span_singleton_prime (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  obtain ⟨Q,_,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal R)
    (by
      intro x hx
      change algebraMap ℤ R x = 0 at hx
      have hx' : x = 0 := (FaithfulSMul.algebraMap_injective ℤ R) (hx.trans (map_zero _).symm)
      rw [hx']
      exact P.zero_mem)
  let K := FractionRing (R ⧸ Q)
  let π : R →+* K := (algebraMap (R ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  have hc : CharP K p := by
    constructor
    intro a
    rw [← map_natCast π,RingHom.comp_apply,map_eq_zero_iff _
      (IsFractionRing.injective (R ⧸ Q) K),Ideal.Quotient.eq_zero_iff_mem]
    have ha : (a:R) = algebraMap ℤ R (a:ℤ) := (map_natCast _ _).symm
    rw [ha]
    change (a:ℤ) ∈ Ideal.under ℤ Q ↔ _
    rw [he,Ideal.mem_span_singleton]
    constructor <;> intro h <;> exact_mod_cast h
  exact ⟨K,inferInstance,hc,⟨π⟩⟩

#print axioms reduction_field

/-- Pass from individual orbit bounds to all active endpoints.
An order r can survive under a proper multiple n. If n = r, the
factor is tested at the given endpoint itself, preserving its sign. -/
theorem support_of_orbit_bounds {U V m : ℕ} (hv : 0 < V) (hu : V < U)
    (hc : U.Coprime V) (hm : 0 < m) {P : ℂ → Prop}
    (low : ∀ x : ℂ, ((V:ℂ)*x^2 / U)^2 = 1 → P x)
    (high : ∀ (x : ℂ) (r : ℕ), 3 ≤ r → IsPrimitiveRoot ((V:ℂ)*x^2 / U) r →
      ∀ (y : ℂ) (n : ℕ), 3 ≤ n → r ∣ n → (r = n → x = y) →
        IsPrimitiveRoot ((V:ℂ)*y^2 / U) n → ∀ F : OrbitFactor y,
        (F.T = 1 ∨ (F.T.Prime ∧ F.T ∣ n ∧ ¬ F.T ∣ U*V ∧
          ∀ q : ℕ, q.Prime → q ∣ n → q ≤ F.T)) → P x) :
    RelationSupport ((U:ℚ)/V) m P := by
  classical
  intro X hi he e k h i hei
  have hu0 := hv.trans hu
  have hu' : (U:ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hv' : (V:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  let z := fun j => (V:ℂ) * X j^2 / U
  let n := fun j => orderOf (z j)
  have hp (j : Fin (2*m)) : z j ^ m = 1 := by
    unfold z
    rw [div_pow,mul_pow,← pow_mul,he,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_pow,
      mul_div_cancel₀ _ (pow_ne_zero m hv'),div_self (pow_ne_zero m hu')]
  have hn (j : Fin (2*m)) : 0 < n j := by
    have hh : n j ∣ m := orderOf_dvd_of_pow_eq_one (hp j)
    exact Nat.pos_of_ne_zero (by intro he'; rw [he',zero_dvd_iff] at hh; omega)
  have hz (j : Fin (2*m)) : IsPrimitiveRoot (z j) (n j) :=
    ⟨pow_orderOf_eq_one _,fun _ h' => orderOf_dvd_of_pow_eq_one h'⟩
  have hn1 (j : Fin (2*m)) : X j ≠ 1 := by
    intro h1
    have hh := he j
    rw [h1,one_pow,← Rat.cast_pow] at hh
    have h' : (1:ℚ) = ((U:ℚ)/V)^m := by exact_mod_cast hh
    have hlt : (1:ℚ) < U/(V:ℚ) := by
      rw [one_lt_div (by positivity : (0:ℚ) < V)]
      exact_mod_cast hu
    exact (one_lt_pow₀ hlt hm.ne').ne h'
  by_cases hr : 3 ≤ n i
  · let S := Finset.univ.filter (fun j => e j ≠ 0 ∧ n i ∣ n j)
    have hs : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hei,dvd_rfl⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S n ⟨i,hs⟩
    have ht : ∃ t, t ∈ S ∧ (n i = n t → X i = X t) ∧ ∀ a ∈ S, n a ≤ n t := by
      by_cases he' : n i = n j
      · exact ⟨i,hs,fun _ => rfl,fun a ha => (hmax a ha).trans_eq he'.symm⟩
      exact ⟨j,hj,fun h' => (he' h').elim,hmax⟩
    obtain ⟨t,ht,hsame,hma⟩ := ht
    obtain ⟨het,hd⟩ := (Finset.mem_filter.mp ht).2
    have hmt (a : Fin (2*m)) (hea : e a ≠ 0) (hda : n t ∣ n a) : n a = n t :=
      le_antisymm (hma a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hea,hd.trans hda⟩))
        (Nat.le_of_dvd (hn a) hda)
    have halg : IsAlgebraic ℚ (X t) := by
      apply IsAlgebraic.of_pow (Nat.mul_pos (by decide : 0 < 2) hm)
      rw [he]
      exact (grid_rat _).pow _
    obtain ⟨F⟩ := OrbitFactor.exists_of_algebraic halg
    exact high _ _ hr (hz i) _ _ (hr.trans (hma i hs)) hd hsame (hz t) F
      (maximal_prime_bound hc hi n hn hz hu0 hn1 h t het hmt
        (hr.trans (hma i hs)) F)
  · apply low
    change z i ^ 2 = 1
    apply ((hz i).pow_eq_one_iff_dvd _).mpr
    have hni := hn i
    rcases (show n i = 1 ∨ n i = 2 by omega) with h'|h'
    · exact (congrArg (fun a : ℕ => a ∣ 2) h').mpr (one_dvd 2)
    · exact (congrArg (fun a : ℕ => a ∣ 2) h').mpr (dvd_refl 2)

#print axioms support_of_orbit_bounds
end BBP.Plane
end

-- ProductCover.lean
/-!
# From integer products to the classification in the plane

The two arithmetic inputs concern roots of unity and integer products only.
No assertion about the dimension of the full multiplier space is used.
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Transform BBP.Dimension

theorem sector_lift_of_phase (hs : PositivePhase) : SectorLift := by
  intro r B a b A hr hb hx ha
  obtain ⟨g,hd,hw⟩ := Compression.build (c := .threeHalves) hs
    (Nat.mul_pos (by decide : 0 < 2) hr) hr (one_mul (2*r)) hb hx ha
  refine ⟨g,hd,?_⟩
  intro i
  rw [hw,Compression.node_one]
  rfl

theorem known_radix_cover (baker : BakerIndependence) (hs : PositivePhase)
    {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|)
    (c : Radix) (hr : powerOf (radix c) B) : W N B = supplied N B := by
  apply le_antisymm _ (supplied_le_W N B)
  obtain ⟨r,hr,he⟩ := hr
  rw [W_gcd_eq baker c hn hb hr he]
  have hp := Nat.gcd_pos_of_pos_left (2*r) hn
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left N (2*r))
  have hl : 0 < N / Nat.gcd N (2*r) := Nat.pos_of_ne_zero (by
    intro e; rw [e,zero_mul] at hd; omega)
  refine le_trans ?_ (supplied_mono (L := Nat.gcd N (2*r)) (D := B)
    ⟨1,_,by decide,hl,by simp,by rw [one_mul,hd]⟩)
  intro x hx
  by_cases h0 : x = 0
  · subst x; exact Submodule.zero_mem _
  obtain ⟨⟨a,b,hab⟩,A,hA⟩ := mem_W.mp hx
  change x = realValue a b at hab
  subst x
  obtain ⟨g,_,_⟩ := Compression.build hs hp hr
    (Nat.div_mul_cancel (Nat.gcd_dvd_right N (2*r))) he h0 hA
  exact g.supplied_value baker (sector_bound_of_lift baker (sector_lift_of_phase hs))

/-- The only possible squared phase orders are 1 and 2. -/
def LowOrder (c : ℚ) (x : ℂ) : Prop := (x^2 / (c:ℂ))^2 = 1

theorem low_order_radix (baker : BakerIndependence) {c : ℚ} {m : ℕ}
    (hc : 1 < c) (hm : 0 < m) (h : RelationSupport c m (LowOrder c))
    {a b : ℚ} {A : ℕ → ℚ} (hx : realValue a b ≠ 0)
    (ha : HasSum (term 1 (c^m) (2*m) A) (realValue a b * Real.pi)) : c = 3 := by
  have hn : 0 < 2*m := Nat.mul_pos (by decide) hm
  have hb : 1 < |c^m| := lt_of_lt_of_le (one_lt_pow₀ hc hm.ne') (le_abs_self _)
  let R : ℂ := (Real.sqrt (c:ℝ) : ℂ)
  have hc' : 1 < (c:ℝ) := by exact_mod_cast hc
  have hR : R^2 = (c:ℂ) := by
    unfold R
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith),Complex.ofReal_ratCast]
  have h0 : R ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hR
    have h' : (0:ℚ) = c := by exact_mod_cast hR
    linarith
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((c^m:ℚ):ℂ)⁻¹ hn
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2*m:ℕ))
  have hz : IsPrimitiveRoot z (2*m) := Complex.isPrimitiveRoot_exp (2*m) hn.ne'
  let η := fun i : Fin (2*m) => (t * z^i.val)⁻¹ / R
  have eq (i : Fin (2*m)) : R * η i = (t * z^i.val)⁻¹ := mul_div_cancel₀ _ h0
  apply quartic_support baker hc hx (rawPoly (2*m) A) η
  · intro j hw
    change Polynomial.aeval (R * η j) _ ≠ 0 at hw
    rw [eq,raw_eval] at hw
    have hp : ((t*z^j.val)⁻¹)^(2*m) = (c:ℂ)^m := by
      rw [inv_pow,mul_pow,ht,← pow_mul,Nat.mul_comm j.val,pow_mul,hz.pow_eq_one,
        one_pow,mul_one,inv_inv,Rat.cast_pow]
    have he := phase_at_of_relationSupport baker hc hm h ha hp (by rw [inv_inv]; exact hw)
    unfold LowOrder at he
    change ((t * z ^ j.val)⁻¹ / R) ^ 4 = 1
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,div_pow,hR]
    exact he
  · refine Eq.trans ?_ ((raw_log_iff hn hb hz ht A a b).mp ha)
    apply Finset.sum_congr rfl
    intro j _
    change Polynomial.aeval (R * η j) _ * Complex.log (1 - (R * η j)⁻¹) = _
    rw [eq,raw_eval,inv_inv]

def LargeRelations : Prop :=
  ∀ U V : ℕ, 0 < V → V < U → U.Coprime V → (∀ t : ℕ, U*V ≠ t^2) →
    5 ≤ U → ∀ m : ℕ, 0 < m → RelationSupport ((U:ℚ)/V) m (LowOrder ((U:ℚ)/V))

theorem plane_radices (baker : BakerIndependence) (large : LargeRelations)
    {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) {x : ℝ}
    (hx : x ∈ W N B) (hx0 : x ≠ 0) : ∃ c : Radix, powerOf (radix c) B := by
  obtain ⟨U,V,r,hv,hu,hcop,hs,_,hr,he,hw⟩ := normal_radix_data baker hn hb
  have small : U < 5 := by
    by_contra! h5
    have hm : 0 < 2*r := Nat.mul_pos (by decide) hr
    have hc : (1:ℚ) < U / (V:ℚ) := by
      rw [one_lt_div (by positivity : (0:ℚ) < V)]
      exact_mod_cast hu
    have hbb : ((U:ℚ)/V)^(2*r) = B^2 := by rw [Nat.mul_comm,pow_mul,← he,sq_abs]
    rw [hw] at hx
    have hp := Nat.gcd_pos_of_pos_left (2*r) hn
    have hd := Nat.div_mul_cancel (Nat.gcd_dvd_right N (2*r))
    have hl : 0 < 2*r / Nat.gcd N (2*r) := Nat.pos_of_ne_zero (by
      intro e; rw [e,zero_mul] at hd; omega)
    have hv' : x ∈ W (2*(2*r)) (((U:ℚ)/V)^(2*r)) :=
      W_mono hp ⟨2,_,by decide,hl,hbb,by rw [Nat.mul_assoc,hd]⟩ hx
    obtain ⟨⟨a,b,hab⟩,A,hA⟩ := mem_W.mp hv'
    change x = realValue a b at hab
    subst x
    have h3 := low_order_radix baker hc hm (large U V hv hu hcop hs h5 _ hm) hx0 hA
    have huv : U = 3 * V := by
      rw [div_eq_iff (by positivity : (V:ℚ) ≠ 0)] at h3
      exact_mod_cast h3
    have hv1 : V = 1 := Nat.eq_one_of_dvd_coprimes hcop (by rw [huv]; exact dvd_mul_left _ _) dvd_rfl
    omega
  rcases plane_small_radix hv hu hcop hs small ⟨r,hr,he⟩ with h|h|h|h
  · exact ⟨.two,h⟩
  · exact ⟨.three,h⟩
  · exact ⟨.threeHalves,h⟩
  · exact ⟨.fourThirds,h⟩

theorem cover_from_products (baker : BakerIndependence)
    (small : PositiveRelations) (large : LargeRelations)
    (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < |B|) : W N B = supplied N B := by
  refine le_antisymm ?_ (supplied_le_W N B)
  intro x hx
  by_cases h : x = 0
  · subst x; exact Submodule.zero_mem _
  obtain ⟨c,hc⟩ := plane_radices baker large hn hb hx h
  rw [← known_radix_cover baker (positivePhase_of_relations baker small) hn hb c hc]
  exact hx

#print axioms known_radix_cover
#print axioms low_order_radix
#print axioms plane_radices
#print axioms cover_from_products

end BBP.Plane
end

-- LargeExclusion.lean
/-!
# Excluding all other primitive rational radices in the plane
-/

noncomputable section
namespace BBP.Plane
open BBP.Coordinates BBP.Dimension

theorem plane_algebraic_endpoint {U V n : ℕ} {y : ℂ}
    (hu : 0 < U) (hv : 0 < V) (hn : 0 < n)
    (hy : IsPrimitiveRoot ((V:ℂ)*y^2 / U) n) : IsAlgebraic ℚ y := by
  have e : y^2 = ((V:ℂ)*y^2 / U)*U / V := by field_simp
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [e]
  rw [div_eq_mul_inv _ (V:ℂ)]
  exact (((hy.isIntegral hn).tower_top (A := ℚ)).isAlgebraic.mul
    (isIntegral_natCast U).isAlgebraic).mul ((isIntegral_natCast V).isAlgebraic.inv)

theorem large_relations : LargeRelations := by
  intro U V hv hu hc hs h5 m hm
  have hu' := hv.trans hu
  refine support_of_orbit_bounds hv hu hc hm ?_ ?_
  · intro x hx
    unfold LowOrder
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_div_eq_mul_div,mul_comm (x^2)]
    exact hx
  intro x r _ _ y n hn _ _ hy F ht
  exfalso
  have hb := plane_algebraic_endpoint hu' hv (by omega) hy
  have he : (V:ℂ)*y^2 = U * ((V:ℂ)*y^2/U) := (mul_div_cancel₀ _ (by positivity)).symm
  apply (not_lt_of_ge h5)
  apply plane_order_small hv hu hc
  refine Or.inr ⟨n,F.T,hn,ht,?_⟩
  rcases F.norm_alternatives hb he hy (by omega) hc hu' hv with h|⟨h,H,hp,hf⟩
  · exact Or.inl h
  · obtain ⟨d,g,hd,e,hdn⟩ := trace_conductor (by omega) hu' hv hs H hp hf
    exact Or.inr ⟨d,g,hd,e,hdn,h⟩

#print axioms plane_algebraic_endpoint
#print axioms large_relations
end BBP.Plane
end

-- FinitePhases.lean
/-!
# From bounded squared orders to the four signed phase lists

At radical order one it suffices to bound the *maximal* active orders.
The subsequent sieve uses no assumptions about signs, split norms, or
the descent through smaller orders. We use reductions of the whole
ring of algebraic integers, and conjugate the relation before reducing.
A quadratic trace test at the residue point separates the two halves
of a split order. The ordinary ternary grid starts at length 24.
-/

noncomputable section
namespace BBP.Plane.FinitePhases

def num : Radix → ℕ
  | .two => 2
  | .three | .threeHalves => 3
  | .fourThirds => 4

def den : Radix → ℕ
  | .two | .three => 1
  | .threeHalves => 2
  | .fourThirds => 3

def period : Radix → ℕ
  | .two => 60
  | .three | .threeHalves => 12
  | .fourThirds => 6

def FreePeriods : Prop :=
  ∀ (c : Radix) (y : ℂ) (n : ℕ), 3 ≤ n →
    IsPrimitiveRoot ((den c:ℂ)*y^2 / num c) n → ∀ F : OrbitFactor y,
      (F.T = 1 ∨ (F.T.Prime ∧ F.T ∣ n ∧ ¬ F.T ∣ num c * den c ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q ≤ F.T)) → n ∣ period c

def BoundedPeriods : Prop :=
  ∀ (c : Radix) (m : ℕ), 0 < m →
    RelationSupport (radix c) m (fun x => ((den c:ℂ) * x^2 / num c) ^ period c = 1)

theorem bounded (H : FreePeriods) : BoundedPeriods := by
  intro c m hm
  rw [show radix c = (num c:ℚ) / den c by cases c <;> norm_num [radix,num,den]]
  refine support_of_orbit_bounds (U := num c) (V := den c)
    (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) hm ?_ ?_
  · intro x hx
    obtain ⟨d,hd⟩ := show 2 ∣ period c by cases c <;> decide
    rw [hd,pow_mul,hx,one_pow]
  · intro x r _ hr y n h3 hd _ hn F hF
    exact (hr.pow_eq_one_iff_dvd _).mpr (hd.trans (H c y n h3 hn F hF))

private def L (c : Radix) := 2 * period c
private def q₁ : Radix → ℕ
  | .two => 15
  | .three => 2
  | .threeHalves | .fourThirds => 1
private def q₂ (c : Radix) := if c = .threeHalves then 5 else q₁ c
private def scale : Radix → ℕ
  | .two | .three => 1
  | .threeHalves | .fourThirds => 2

private def step (c : Radix) (j u : ℕ) :=
  (shift c u / (120 / L c) + u*j) % L c

private def walk (c : Radix) (j : ℕ) : List ℕ → ℕ
  | [] => j
  | u::us => walk c (step c j u) us

-- (residue characteristic, exponent test, canonical conjugate)
private def casesFor : Radix → List (ℕ × ℕ × ℕ)
  | .two =>
    [(61,60,1),(331,30,2),(151,15,4),(11,10,6),(41,20,9),(1321,60,11),(31,5,12),(7,3,20),
     (13,12,25)]
  | .three =>
    [(73,12,1),(5,4,3),(13,3,4),(7,6,10)]
  | .threeHalves =>
    [(7,6,2),(13,4,3),(19,3,4),(5,2,6),(61,12,7)]
  | .fourThirds =>
    [(37,3,2),(7,2,3),(13,6,5)]

private def paths : Radix → List (List ℕ)
  | .two =>
    [[],[],[],[],[],[],[],[7,7,7],[7,19,41],[],[],[],[],[7,41],[7,19],[],[19],[7,119],[7],
     [7,7,41],[],[],[19,119],[7,41],[7,19],[],[7,19,41,119],[],[7,7,7],[19],[],[7,7,19],
     [7,19,119],[7,19],[7,119],[],[7],[7,7,7,41],[41,119],[7,7,19],[19,41],[41],[7,19],
     [7,7,7,119],[41],[],[7,41],[7,7,7,41],[19],[7,7],[],[],[7],[7],[19],[7],[19,41],[7,7,7,19],
     [19,41],[7,7],[],[7,7,119],[19,41,119],[7,7,7],[7,7,19],[41],[19,119],[7,119],[7,119],[],[],
     [7,7,119],[19,119],[7,7,7,19],[7,41,119],[],[7,7],[7,7,7],[7,19,119],[19],[19],[7,7],[41],
     [7,7,7,19],[7,119],[],[7],[7],[7,19],[7,7,41],[],[41],[7,41],[],[7,19,41],[119],[7,19,119],
     [7,19],[19],[],[41],[7,7,19],[7,119],[7],[19,119],[],[7,19,119],[7,19],[119],[119],[],[19],
     [7,7,7,19],[7,7,7,119],[119],[],[119],[],[119],[119]]
  | .three =>
    [[],[],[],[],[],[41],[],[19],[41],[7],[],[19,41],[],[7,19],[41],[41],[7],[19,119],[],[7],
     [119],[19],[],[119]]
  | .threeHalves =>
    [[],[],[],[],[],[],[],[],[41],[7],[19,41],[41],[],[7],[19],[41],[7],[119],[19],[],[119],[119],
     [41],[]]
  | .fourThirds =>
    [[],[],[],[],[41],[],[],[41],[7],[41],[119],[]]

private def zero4 : ℕ × ℕ × ℕ × ℕ := (0,0,0,0)

private def powers : Radix → List (ℕ × ℕ × ℕ × ℕ)
  | .two =>
    [zero4,(8,53,8,53),zero4,(3,18,3,18),zero4,(2,11,2,11),zero4,(53,8,53,8),zero4,(8,13,8,13),
     zero4,(23,38,23,38),zero4,(38,23,38,23),zero4,(1,0,1,0),zero4,(8,53,8,53),zero4,
     (23,38,23,38),zero4,(18,3,18,3),zero4,(53,8,53,8),zero4,(8,5,8,5),zero4,(3,18,3,18),zero4,
     (38,23,38,23),zero4,(53,8,53,8),zero4,(8,13,8,13),zero4,(11,2,11,2),zero4,(38,23,38,23),
     zero4,(13,8,13,8),zero4,(8,53,8,53),zero4,(23,38,23,38),zero4,(2,3,2,3),zero4,(53,8,53,8),
     zero4,(8,53,8,53),zero4,(3,18,3,18),zero4,(38,23,38,23),zero4,(5,8,5,8),zero4,(8,13,8,13),
     zero4,(23,38,23,38),zero4,(38,23,38,23),zero4,(13,8,13,8),zero4,(8,5,8,5),zero4,
     (23,38,23,38),zero4,(18,3,18,3),zero4,(53,8,53,8),zero4,(8,53,8,53),zero4,(3,2,3,2),zero4,
     (38,23,38,23),zero4,(53,8,53,8),zero4,(8,13,8,13),zero4,(23,38,23,38),zero4,(2,11,2,11),
     zero4,(13,8,13,8),zero4,(8,53,8,53),zero4,(23,38,23,38),zero4,(18,3,18,3),zero4,(5,8,5,8),
     zero4,(8,53,8,53),zero4,(3,18,3,18),zero4,(38,23,38,23),zero4,(53,8,53,8),zero4,(0,1,0,1),
     zero4,(23,38,23,38),zero4,(38,23,38,23),zero4,(13,8,13,8),zero4,(8,53,8,53),zero4,
     (11,2,11,2),zero4,(18,3,18,3),zero4,(53,8,53,8)]
  | .three =>
    [zero4,zero4,(1,0,1,0),zero4,zero4,zero4,zero4,zero4,zero4,zero4,(3,4,3,4),zero4,zero4,zero4,
     (4,3,4,3),zero4,zero4,zero4,zero4,zero4,zero4,zero4,(0,1,0,1),zero4]
  | .threeHalves =>
    [zero4,(1,0,3,10),zero4,zero4,zero4,(3,10,1,0),zero4,(4,9,6,7),zero4,zero4,zero4,(6,7,4,9),
     zero4,(7,6,9,4),zero4,zero4,zero4,(9,4,7,6),zero4,(10,3,0,1),zero4,zero4,zero4,(0,1,10,3)]
  | .fourThirds =>
    [zero4,(1,0,1,0),zero4,zero4,zero4,(3,4,3,4),zero4,(4,3,4,3),zero4,zero4,zero4,(0,1,0,1)]


private def word (c : Radix) (j : ℕ) := ((paths c)[j]?).getD []

private def canon (c : Radix) (j : ℕ) := walk c j (word c j)

private def ceq (p x y : ℕ) : Prop := p ∣ x-y ∧ p ∣ y-x

private instance (p x y : ℕ) : Decidable (ceq p x y) := by unfold ceq; infer_instance

private def testPower (c : Radix) (p t a : ℕ) : Bool :=
  decide (ceq p (num c ^ a) (den c ^ a) ↔ L c ∣ 2*t*a)

private def scaled (c : Radix) (a : ℕ) := den c ^ a * num c ^ (L c - a)

private def matchPower (c : Radix) (t a q : ℕ) : Prop :=
  a ≤ L c ∧ (2*t*a) % L c = (t+q) % L c

private instance (c : Radix) (t a q : ℕ) : Decidable (matchPower c t a q) := by
  unfold matchPower
  infer_instance

private def testTrace (c : Radix) (p t : ℕ) : Bool :=
  let d := ((powers c)[t]?).getD zero4
  decide (matchPower c t d.1 (q₁ c) → matchPower c t d.2.1 (L c - q₁ c) →
    matchPower c t d.2.2.1 (q₂ c) → matchPower c t d.2.2.2 (L c - q₂ c) →
    ceq p (2 * den c * num c ^ L c)
      (scale c * (scaled c d.1 + scaled c d.2.1 + scaled c d.2.2.1 + scaled c d.2.2.2)))

private def checkClass (c : Radix) (r : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1.Prime ∧ ¬ r.1 ∣ L c ∧ ¬ r.1 ∣ num c ∧ ¬ r.1 ∣ den c ∧
    ceq r.1 (num c ^ period c) (den c ^ period c)) &&
  (List.range (L c)).all fun t =>
    decide (testPower c r.1 t r.2.1 = true →
      testPower c r.1 t (L c / Nat.gcd (L c) (2*t)) = true →
      testTrace c r.1 t = true → canon c t = r.2.2)

private def good (c : Radix) (j : ℕ) : Prop :=
  let i := j / (L c / M c)
  i < M c ∧ i ∈ phases c ∧ 120 / M c * i = 120 / L c * j

private instance (c : Radix) (j : ℕ) : Decidable (good c j) := by
  unfold good
  infer_instance

private def checkNode (c : Radix) (j : ℕ) : Bool :=
  (word c j).all (fun u => decide (u = 7 ∨ u = 19 ∨ u = 41 ∨ u = 119)) &&
  (decide (good c j) || (casesFor c).any (fun r => decide (canon c j = r.2.2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem class_checks (c : Radix) :
    (casesFor c).all (checkClass c) = true := by
  cases c <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem node_checks (c : Radix) :
    (List.range (L c)).all (checkNode c) = true := by
  cases c <;> decide +kernel

private theorem cast_test {K : Type} [Field K] {p : ℕ} [CharP K p] (a b : ℕ) :
    ceq p a b ↔ (a : K) = (b : K) := by
  unfold ceq
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,and_iff_right (dvd_zero _),
      ← CharP.cast_eq_zero_iff K p, Nat.cast_sub h, sub_eq_zero, eq_comm]
  · rw [Nat.sub_eq_zero_of_le h,and_iff_left (dvd_zero _),
      ← CharP.cast_eq_zero_iff K p, Nat.cast_sub h, sub_eq_zero]

private theorem residue_tests {K : Type} [Field K] {p : ℕ} [CharP K p]
    (c : Radix) {z D : K} (hz : IsPrimitiveRoot z (L c))
    (hu : (num c : K) ≠ 0)
    (ht : 2*D = scale c *
      (z^q₁ c + z^(L c - q₁ c) + z^q₂ c + z^(L c - q₂ c)))
    (t : ℕ) (he : D*z^t = den c) (he' : z^(2*t) = (den c:K)/num c) :
    (∀ a, testPower c p t a = true) ∧ testTrace c p t = true := by
  constructor
  · intro a
    apply decide_eq_true
    rw [cast_test (K := K),Nat.cast_pow,Nat.cast_pow,
      ← hz.pow_eq_one_iff_dvd,pow_mul,he',div_pow,div_eq_iff (pow_ne_zero _ hu),
      one_mul,eq_comm]
  · have transfer (a q : ℕ) (ha : matchPower c t a q) :
        (scaled c a : K) = z^q * z^t * (num c : K)^L c := by
      have modpow (i : ℕ) : z^(i % L c) = z^i := by
        rw [hz.eq_orderOf]
        exact pow_mod_orderOf z i
      have hm : z^q * z^t = ((den c:K)/num c)^a := by
        rw [← pow_add,Nat.add_comm q,← he',← pow_mul,← modpow (t+q),
          ← modpow (2*t*a),ha.2]
      rw [hm,div_pow,scaled,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      conv_rhs =>
        rw [show (num c : K)^L c = (num c : K)^a * (num c : K)^(L c-a) by
          rw [← pow_add,Nat.add_sub_of_le ha.1], ← mul_assoc,
          div_mul_cancel₀ _ (pow_ne_zero _ hu)]
    apply decide_eq_true
    intro h₁ h₂ h₃ h₄
    rw [cast_test (K := K)]
    push_cast
    rw [transfer _ _ h₁,transfer _ _ h₂,transfer _ _ h₃,transfer _ _ h₄,← he]
    linear_combination z^t * (num c : K)^L c * ht

private theorem hit {K : Type} [Field K] (c : Radix)
    {r : ℕ × ℕ × ℕ} (hr : r ∈ casesFor c) [CharP K r.1]
    {z D : K} (hz : IsPrimitiveRoot z (L c))
    (hd : D^2 = (num c:K)*den c)
    (ht : 2*D = scale c *
      (z^q₁ c + z^(L c - q₁ c) + z^q₂ c + z^(L c - q₂ c))) :
    ∃ t < L c, canon c t = r.2.2 ∧ D * z^t = den c := by
  have h := List.all_eq_true.mp (class_checks c) r hr
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,hu,hv,hp⟩ := of_decide_eq_true h₁
  have hu' : (num c:K) ≠ 0 := fun h => hu ((CharP.cast_eq_zero_iff K r.1 _).mp h)
  have hv' : (den c:K) ≠ 0 := fun h => hv ((CharP.cast_eq_zero_iff K r.1 _).mp h)
  have hD : D ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 2 ≠ 0)] at hd
    exact mul_ne_zero hu' hv' hd.symm
  have hs : ((den c:K) / D)^2 = (den c:K) / num c := by
    rw [div_pow,hd,sq,mul_div_mul_right _ _ hv']
  have ep : ((den c:K) / D)^L c = 1 := by
    rw [cast_test (K := K),Nat.cast_pow,Nat.cast_pow] at hp
    rw [L,pow_mul,hs,div_pow,hp,div_self (pow_ne_zero _ hv')]
  let : NeZero (L c) := ⟨by cases c <;> decide⟩
  obtain ⟨t,htl,he⟩ := hz.eq_pow_of_pow_eq_one ep
  have h₃ : D*z^t = den c := by rw [he,mul_div_cancel₀ _ hD]
  have h₄ : z^(2*t) = (den c:K)/num c := by rw [Nat.mul_comm,pow_mul,he,hs]
  obtain ⟨hm,hn⟩ := residue_tests (p := r.1) c hz hu' ht t h₃ h₄
  have hh := List.all_eq_true.mp h₂ t (List.mem_range.mpr htl)
  exact ⟨t,htl,(of_decide_eq_true hh) (hm _) (hm _) hn,h₃⟩

private def zeta (c : Radix) := standardRoot ^ (120 / L c)
private def node (c : Radix) (j : ℕ) := radius c * zeta c ^ j

private theorem zeta_prim (c : Radix) : IsPrimitiveRoot (zeta c) (L c) :=
  IsPrimitiveRoot.pow (by decide : 0 < 120) CoreData.primitive_root
    (show 120 = 120 / L c * L c by cases c <;> decide)

private theorem pair_trace (a : ℕ) (ha : a ≤ 120) (θ : ℝ)
    (h : (a:ℝ) * (2 * Real.pi / 120) = θ) :
    standardRoot^a + standardRoot^(120-a) = 2 * (Real.cos θ : ℂ) := by
  have hz : standardRoot^a = Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [standardRoot,← Complex.exp_natCast_mul,← h]
    push_cast
    congr 1
    ring
  have h' : standardRoot^(120-a) = (standardRoot^a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel ha,CoreData.primitive_root.pow_eq_one]
  rw [h',hz,← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,
    Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
private theorem trace_radius (c : Radix) :
    2*((den c:ℂ)*radius c) = scale c *
      (zeta c^q₁ c + zeta c^(L c - q₁ c) + zeta c^q₂ c + zeta c^(L c - q₂ c)) := by
  have h15 := pair_trace 15 (by decide) (Real.pi/4) (by push_cast; ring)
  have h10 := pair_trace 10 (by decide) (Real.pi/6) (by push_cast; ring)
  have h5 := pair_trace 5 (by decide) (Real.pi/4 - Real.pi/6) (by push_cast; ring)
  have h25 := pair_trace 25 (by decide) (Real.pi/4 + Real.pi/6) (by push_cast; ring)
  norm_num [Real.cos_add,Real.cos_sub,Real.cos_pi_div_four,Real.cos_pi_div_six,
    Real.sin_pi_div_four,Real.sin_pi_div_six] at h15 h10 h5 h25
  cases c <;> norm_num [radius,zeta,scale,L,period,den,q₂,q₁,← pow_mul]
  · linear_combination -2*h15
  · linear_combination -2*h10
  · linear_combination -h5 - h25
  · linear_combination -2*h10

private theorem walk_conj (c : Radix) (j : ℕ) (us : List ℕ)
    (h : us.all (fun u => decide (u = 7 ∨ u = 19 ∨ u = 41 ∨ u = 119)) = true) :
    ∃ σ : AutC, σ (node c j) = node c (walk c j us) := by
  induction us generalizing j with
  | nil => exact ⟨AlgEquiv.refl, rfl⟩
  | cons u us ih =>
    obtain ⟨hu,hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨σ,hσ⟩ := moves_exists CoreData.primitive_root (of_decide_eq_true hu)
    obtain ⟨τ,hτ⟩ := ih (step c j u) hrest
    refine ⟨σ.trans τ,?_⟩
    change τ (σ (node c j)) = node c (walk c (step c j u) us)
    rw [← hτ]
    apply congrArg τ
    have hs : 120 / L c * (shift c u / (120 / L c)) = shift c u := by
      rcases of_decide_eq_true hu with rfl|rfl|rfl|rfl <;> cases c <;> decide
    have hpow (i : ℕ) : zeta c ^ (i % L c) = zeta c ^ i := by
      rw [(zeta_prim c).eq_orderOf]
      exact pow_mod_orderOf _ _
    rw [node,node,step,hpow,pow_add,map_mul,hσ.rad,map_pow,zeta,map_pow,hσ.root,
      ← pow_mul standardRoot _ (shift c u / (120 / L c)),hs,
      ← pow_mul standardRoot u,Nat.mul_comm u (120 / L c),pow_mul,pow_mul _ u j]
    ring

private theorem canon_conj (c : Radix) {j : ℕ} (hj : j < L c) :
    ∃ σ : AutC, σ (node c j) = node c (canon c j) :=
  walk_conj c _ _ (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (node_checks c) j (List.mem_range.mpr hj))).1

private theorem pick_class (c : Radix) {j : ℕ} (hj : j < L c)
    (hn : ¬ Allowed c (node c j)) : ∃ r ∈ casesFor c, canon c j = r.2.2 := by
  have h := List.all_eq_true.mp (node_checks c) j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with h'|h'
  · obtain ⟨hi,hp,he⟩ := of_decide_eq_true h'
    apply False.elim
    apply hn
    exact ⟨_,hi,hp,by rw [node,zeta,← pow_mul,he]⟩
  obtain ⟨r,hr,hh⟩ := List.any_eq_true.mp h'
  exact ⟨r,hr,of_decide_eq_true hh⟩

private abbrev R := integralClosure ℤ ℂ
private abbrev incl : R →ₐ[ℤ] ℂ := R.val
private theorem incl_inj : Function.Injective incl := fun _ _ h => Subtype.ext h

private theorem num_den (c : Radix) : (radix c:ℂ) = (num c:ℂ) / den c := by
  cases c <;> norm_num [radix,num,den]

private theorem pos_num (c : Radix) : 0 < num c := by cases c <;> decide
private theorem pos_den (c : Radix) : 0 < den c := by cases c <;> decide

private theorem D_square (c : Radix) :
    ((den c:ℂ) * radius c)^2 = (num c:ℂ) * den c := by
  have hv : (den c:ℂ) ≠ 0 := by exact_mod_cast (pos_den c).ne'
  rw [mul_pow,radius_square,num_den]
  field_simp

private theorem lift_hit (c : Radix) {r : ℕ × ℕ × ℕ} (hr : r ∈ casesFor c)
    {K : Type} [Field K] [CharP K r.1] (π : R →+* K) (hl : (L c:K) ≠ 0) :
    ∃ t < L c, canon c t = r.2.2 ∧ ∃ x : R, incl x = (den c:ℂ) * node c t ∧
      π x = den c := by
  have zmem : zeta c ∈ R := by
    change IsIntegral ℤ (zeta c)
    apply IsIntegral.of_pow (show 0 < L c by cases c <;> decide)
    rw [(zeta_prim c).pow_eq_one]
    exact isIntegral_one
  have dmem : (den c:ℂ)*radius c ∈ R := by
    change IsIntegral ℤ ((den c:ℂ)*radius c)
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [D_square]
    rw [← map_natCast (algebraMap ℤ ℂ) (num c),← map_natCast (algebraMap ℤ ℂ) (den c),
      ← map_mul]
    exact isIntegral_algebraMap
  let z : R := ⟨_,zmem⟩
  let D : R := ⟨_,dmem⟩
  have hz : incl z = zeta c := rfl
  have hd : incl D = (den c:ℂ)*radius c := rfl
  have hp : z^L c = 1 := by
    apply incl_inj
    rw [map_pow,hz,(zeta_prim c).pow_eq_one,map_one]
  have hz' : IsPrimitiveRoot (π z) (L c) := by
    refine ⟨by rw [← map_pow,hp,map_one],?_⟩
    intro a ha
    have he : z^a = 1 := by
      apply power_fibre π hl (by rw [map_one]; exact one_ne_zero)
      · rw [← pow_mul,Nat.mul_comm,pow_mul,hp,one_pow,one_pow]
      · rw [map_pow,ha,map_one]
    apply (zeta_prim c).dvd_of_pow_eq_one
    rw [← hz,← map_pow,he,map_one]
  have hh : D^2 = (num c:R)*den c := by
    apply incl_inj
    rw [map_pow,hd,D_square,map_mul,map_natCast,map_natCast]
  have tr : 2*D = scale c *
      (z^q₁ c + z^(L c-q₁ c) + z^q₂ c + z^(L c-q₂ c)) := by
    apply incl_inj
    simpa only [map_mul,map_ofNat,map_natCast,map_add,map_pow,hz,hd] using trace_radius c
  obtain ⟨t,ht,hct,hx⟩ := hit c hr hz' (D := π D)
    (by simpa only [map_mul,map_pow,map_natCast] using congrArg π hh)
    (by simpa only [map_mul,map_ofNat,map_natCast,map_add,map_pow] using congrArg π tr)
  exact ⟨t,ht,hct,D*z^t,by rw [map_mul,map_pow,hd,hz,node,mul_assoc],
    by rw [map_mul,map_pow,hx]⟩

private theorem full_power (c : Radix) (m : ℕ) {x : ℂ}
    (he : x^(2*m) = (radix c:ℂ)^m) :
    ((den c:ℂ)*x)^(2*m) = ((num c:ℂ)*den c)^m := by
  have hv : (den c:ℂ) ≠ 0 := by exact_mod_cast (pos_den c).ne'
  rw [mul_pow,he,num_den,pow_mul,← mul_pow]
  congr 1
  field_simp

private theorem from_period (c : Radix) {x : ℂ}
    (he : ((den c:ℂ)*x^2 / num c)^period c = 1) :
    (x / radius c)^L c = 1 := by
  have hv : (den c:ℂ) ≠ 0 := by exact_mod_cast (pos_den c).ne'
  have hu : (num c:ℂ) ≠ 0 := by exact_mod_cast (pos_num c).ne'
  rw [L,pow_mul,div_pow,radius_square,num_den]
  refine Eq.trans ?_ he
  congr 1
  field_simp

private theorem rad_ne (c : Radix) : radius c ≠ 0 := by
  intro h
  have he := radius_square c
  rw [h] at he
  cases c <;> norm_num [radix] at he

private theorem on_grid (c : Radix) {x : ℂ}
    (he : ((den c:ℂ)*x^2 / num c)^period c = 1) :
    ∃ j < L c, x = node c j := by
  let : NeZero (L c) := ⟨by cases c <;> decide⟩
  obtain ⟨j,hj,hx⟩ := (zeta_prim c).eq_pow_of_pow_eq_one (from_period c he)
  exact ⟨j,hj,by rw [node,hx,mul_div_cancel₀ _ (rad_ne c)]⟩

/- Active factors in the same fixed power fibre cannot collide modulo
a prime away from its degree. The other endpoints need not lie in that
fibre. Their integrality follows separately from the original grid. -/
set_option maxHeartbeats 1000000 in
private theorem barred (c : Radix) {m : ℕ} (hm : 0 < m)
    {X : Fin (2*m) → ℂ} (hi : Function.Injective X)
    (he : ∀ i, X i ^ (2*m) = (radix c:ℂ)^m)
    {e : Fin (2*m) → ℤ} {k : ℤ}
    (hp : (∏ i, (1-(X i)⁻¹) ^ e i) = (-1:ℂ)^k)
    (hg : ∀ i, e i ≠ 0 → ((den c:ℂ) * X i^2 / num c)^period c = 1)
    {K : Type} [Field K] (π : R →+* K)
    (hl : (L c:K) ≠ 0) (hu : (num c:K) ≠ 0) (hv : (den c:K) ≠ 0)
    (j : Fin (2*m)) (hj : e j ≠ 0) (τ : AutC) (x : R)
    (hx : incl x = (den c:ℂ) * τ (X j)) (hh : π x = (den c:K)) : False := by
  let Y : Fin (2*m) → ℂ := fun i => (den c:ℂ) * τ (X i)
  have hY (i : Fin (2*m)) : Y i^(2*m) = ((num c:ℂ)*den c)^m := by
    simpa only [Y,map_mul,map_natCast,map_pow] using congrArg τ (full_power c m (he i))
  have hmem (i : Fin (2*m)) : Y i ∈ R := by
    change IsIntegral ℤ (Y i)
    apply IsIntegral.of_pow (Nat.mul_pos (by decide : 0 < 2) hm)
    rw [hY]
    rw [← map_natCast (algebraMap ℤ ℂ) (num c),← map_natCast (algebraMap ℤ ℂ) (den c),
      ← map_mul,← map_pow]
    exact isIntegral_algebraMap
  let y : Fin (2*m) → R := fun i => ⟨_,hmem i⟩
  have hy (i : Fin (2*m)) : incl (y i) = Y i := rfl
  have hgrid (i : Fin (2*m)) (hei : e i ≠ 0) :
      (y i)^L c = ((num c:R)*den c)^period c := by
    have hx' : X i^L c = (radix c:ℂ)^period c := by
      have h1 := from_period c (hg i hei)
      rw [div_pow,div_eq_iff (pow_ne_zero _ (rad_ne c)),one_mul,L,
        pow_mul (radius c),radius_square] at h1
      exact h1
    apply incl_inj
    rw [map_pow,hy,map_pow,map_mul,map_natCast,map_natCast]
    simpa only [Y,L,map_mul,map_natCast,map_pow] using
      congrArg τ (full_power c (period c) hx')
  have hπ (i : Fin (2*m)) : π (y i) ≠ 0 := by
    have he' : y i^(2*m) = ((num c:R)*den c)^m := by
      apply incl_inj
      rw [map_pow,hy,hY,map_pow,map_mul,map_natCast,map_natCast]
    have h := congrArg π he'
    intro hz
    rw [map_pow,hz,zero_pow (Nat.mul_pos (by decide : 0 < 2) hm).ne',
      map_pow,map_mul,map_natCast,map_natCast] at h
    exact pow_ne_zero _ (mul_ne_zero hu hv) h.symm
  have hv' : (den c:ℂ) ≠ 0 := by exact_mod_cast (pos_den c).ne'
  have hnu (i : Fin (2*m)) : incl (y i - den c) ≠ 0 := by
    rw [map_sub,hy,map_natCast,sub_ne_zero]
    intro h
    have h1 : X i = 1 := τ.injective (by
      rw [map_one]
      exact mul_left_cancel₀ hv' (h.trans (mul_one _).symm))
    have h2 := he i
    rw [h1,one_pow,← Rat.cast_pow] at h2
    have heq : (1:ℚ) = radix c^m := by exact_mod_cast h2
    have hgt : 1 < radix c := by cases c <;> norm_num [radix]
    exact (one_lt_pow₀ hgt hm.ne').ne heq
  have hrel : (∏ i, (incl (y i - den c) / incl (y i)) ^ e i) = (-1:ℂ)^k := by
    have h := congrArg τ hp
    simp only [map_prod,map_sub,map_one,map_inv₀,map_zpow₀,map_neg] at h
    refine Eq.trans ?_ h
    refine Finset.prod_congr rfl ?_
    intro i _
    have hz : τ (X i) ≠ 0 := by
      intro h0
      have hy0 : y i = 0 := incl_inj (by simp only [hy,Y,h0,mul_zero,map_zero])
      exact hπ i (by rw [hy0,map_zero])
    simp only [map_sub,hy,map_natCast,Y]
    congr 1
    field_simp
  have hx' : y j = x := incl_inj ((hy j).trans hx.symm)
  apply hj
  refine no_single_residue incl.toRingHom incl_inj π (fun i => y i - den c) y
    hnu hπ hrel j (by rw [hx',map_sub,map_natCast,hh,sub_self]) ?_
  intro i hei hz
  rw [map_sub,map_natCast,sub_eq_zero] at hz
  have heq : y i = y j := power_fibre π hl (hπ j)
    ((hgrid i hei).trans (hgrid j hj).symm) (by rw [hx',hh,hz])
  apply hi
  apply τ.injective
  apply mul_left_cancel₀ hv'
  exact (hy i).symm.trans ((congrArg incl heq).trans (hy j))

theorem support (H : BoundedPeriods) : PositiveRelations := by
  intro c m hm X hi he e k hp j hj
  have hg := H c m hm X hi he e k hp
  obtain ⟨a,ha,hx⟩ := on_grid c (hg j hj)
  by_contra hn
  rw [hx] at hn
  obtain ⟨r,hr,hcan⟩ := pick_class c ha hn
  have h := List.all_eq_true.mp (class_checks c) r hr
  obtain ⟨hpr,hL,hU,hV,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨K,hK,hchar,⟨π⟩⟩ := reduction_field r.1 hpr
  have hl : (L c:K) ≠ 0 := fun hh => hL ((CharP.cast_eq_zero_iff K r.1 _).mp hh)
  have hu : (num c:K) ≠ 0 := fun hh => hU ((CharP.cast_eq_zero_iff K r.1 _).mp hh)
  have hv : (den c:K) ≠ 0 := fun hh => hV ((CharP.cast_eq_zero_iff K r.1 _).mp hh)
  obtain ⟨t,ht,hct,x,hx₁,hx₂⟩ := lift_hit c hr π hl
  obtain ⟨σ,hσ⟩ := canon_conj c ha
  obtain ⟨τ,hτ⟩ := canon_conj c ht
  refine barred c hm hi he hp hg π hl hu hv j hj (σ.trans τ.symm) x ?_ hx₂
  change incl x = (den c:ℂ) * τ.symm (σ (X j))
  rw [hx,hσ,hcan,← hct,← hτ,τ.symm_apply_apply,hx₁]

#print axioms bounded
#print axioms support
end BBP.Plane.FinitePhases
end

-- SmallExclusion.lean
/-!
# The remaining four radices

An excluded period would have a prime factor q whose power-map fibres
force the absolute norm to exceed q. The local argument bounds that
same integer by q. This treats every positive period at once.
-/

noncomputable section
namespace BBP.Plane
open FinitePhases

def splitBase : Radix → ℕ
  | .two => 4
  | .three => 6
  | .threeHalves => 12
  | .fourThirds => 6

theorem free_periods : FreePeriods := by
  intro c y n hn hy F ht
  have hv : 0 < den c := by cases c <;> decide
  have hu : den c < num c := by cases c <;> decide
  have hc : (num c).Coprime (den c) := by cases c <;> decide
  have hn' : 0 < n := by omega
  have hu' := hv.trans hu
  have hb := plane_algebraic_endpoint hu' hv hn' hy
  have he : (den c:ℂ)*y^2 = num c * ((den c:ℂ)*y^2/num c) :=
    (mul_div_cancel₀ _ (by positivity)).symm
  rcases F.norm_alternatives hb he hy (by omega) hc hu' hv with h|⟨_,H,hp,hf⟩
  · obtain ⟨h2,_,hd⟩ := full_orbit_cutoff hv hu hn ht h
    have heq : c = .two := by cases c <;> simp [num] at h2 ⊢
    rw [heq]
    exact hd
  · let d := splitBase c / 2
    let g := if c = .fourThirds then 2 else 1
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := by cases c <;> decide
    have hd2 : num c = 2 → d = 2 := by cases c <;> decide
    have hg : 0 < g := by cases c <;> decide
    have hUV : num c * den c = d*g^2 := by cases c <;> decide
    obtain ⟨m,hm,hen⟩ := split_order_scaled hn' hd hg hUV H hp hf
    have bound := split_cutoff F hb he hy hn' hv hu hc hd hd2 hg hUV hm hen ht
    cases c with
    | two => exact bound
    | three => exact (show n ∣ 6 from bound).trans (by decide : 6 ∣ 12)
    | threeHalves => exact bound
    | fourThirds => exact bound

theorem all_phases : PositiveRelations := support (bounded free_periods)

#print axioms split_cutoff
#print axioms free_periods
#print axioms all_phases

end BBP.Plane
end

-- ExactPlane.lean
/-!
# The six degree-one types in the rational plane generated by 1 and √3

The only assumptions on the input are positive length and a signed
rational base of absolute value greater than one. The multiplier is
allowed to be any member of the plane. Primitivity compares the entire
space of attainable values with the span inherited from shorter types.
-/

namespace BBP.Plane
open BBP.Coordinates BBP.Dimension

theorem four_plane_radices {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|)
    {x : ℝ} (hx : x ∈ W N B) (h0 : x ≠ 0) : ∃ c : Radix, powerOf (radix c) B :=
  plane_radices baker_verified large_relations hn hb hx h0

theorem exact_plane (N : ℕ) (B : ℚ) (hn : 0 < N) (hb : 1 < |B|) :
    W N B = supplied N B :=
  cover_from_products baker_verified all_phases large_relations N B hn hb

theorem exactly_six {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) :
    Primitive W N B ↔ ∃ i : Row, N = i.N ∧ B = i.B :=
  primitive_iff W exact_plane hn hb

theorem no_seventh {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) :
    Primitive W N B ↔
      (N = 2 ∧ B = -3) ∨ (N = 3 ∧ B = -8) ∨ (N = 4 ∧ B = -4) ∨
      (N = 6 ∧ B = -64/27) ∨ (N = 12 ∧ B = -64) ∨ (N = 12 ∧ B = -729/64) := by
  rw [exactly_six hn hb]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    cases i <;> simp [Row.N,Row.B]
  · rintro (h|h|h|h|h|h)
    · exact ⟨.L1,h⟩
    · exact ⟨.L2,h⟩
    · exact ⟨.L3,h⟩
    · exact ⟨.L4,h⟩
    · exact ⟨.L5,h⟩
    · exact ⟨.L6,h⟩

#print axioms four_plane_radices
#print axioms exact_plane
#print axioms exactly_six
#print axioms no_seventh

end BBP.Plane

#eval Lean.versionString
#check True.intro
