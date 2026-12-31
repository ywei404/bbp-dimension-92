import OrderUpperBase
import OrderPositive

/-! # The prime-orders theorem of Section 11

This joins the existential positive direction to the unrestricted
single-block exclusion. The second assertion allows finite rational
combinations of signed dyadic blocks.
-/

namespace BBP.Prime13
open BBP.Transform
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- The classification of odd prime orders for every nonzero exponent. -/
theorem prime_orders {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 1 ≤ a) (hap : a < p) :
    Represented p a ↔ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
  refine ⟨?_, positive_orders ha hap⟩
  rintro ⟨W,hw,hw0,B,N,A,hB,hN,hs⟩
  have h := single_prime_bound hp ho ha hap hw hw0 B N A hB hN hs
  have lower := hp.two_le
  interval_cases p <;> first
    | exact absurd hp (by decide)
    | exact absurd ho (by decide)
    | decide

/-- The signed-dyadic exclusion, including finite rational combinations. -/
theorem no_high_signed {p a : ℕ} {W : ℝ} (hp : p.Prime) (h17 : 17 ≤ p)
    (ha : 1 ≤ a) (hap : a < p) (hw : W ∈ sineSpace p) (hw0 : W ≠ 0)
    {κ : Type*} (I : Finset κ) (w : κ → ℚ) (x : κ → ℝ)
    (h : ∀ i ∈ I, ∃ (L k : ℕ) (B : ℚ) (A : ℕ → ℚ),
      0 < L ∧ 0 < k ∧ |B| = 2^k ∧ HasSum (term 1 B L A) (x i)) :
    (∑ i ∈ I, (w i : ℝ)*x i) ≠ target p a W := by
  intro he
  have ho := hp.odd_of_ne_two (by omega)
  have := signed_prime_bound hp ho ha hap hw hw0 I w x h he
  omega

#check prime_orders
#check no_high_signed
#print axioms prime_orders
#print axioms no_high_signed
end BBP.Prime13
