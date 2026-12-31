import PrincipalData

/-!
# The primitive components of the catalogue

Each primitive base has either a numerator or a denominator equal to 2
or 3 in lowest terms. A proper positive rational power cannot do this.
-/

namespace BBP.Formal94
open BBP.Prime13

private theorem noSmallPower {n k : ℕ} (hk : 1 < k) (h : 1 < n^k ∧ n^k < 4) :
    False := by
  have hn : 2 ≤ n := by
    by_contra! lt
    have h1 := Nat.pow_le_pow_left (show n ≤ 1 by omega) k
    rw [one_pow] at h1
    omega
  have h4 : 4 ≤ n^k :=
    calc
      4 = 2^2 := rfl
      _ ≤ n^2 := Nat.pow_le_pow_left hn _
      _ ≤ n^k := Nat.pow_le_pow_right (by omega) hk
  exact h.2.not_ge h4

private theorem primitiveOfSmall {c : ℚ} (hc : 1 < c)
    (small : (1 < c.num.natAbs ∧ c.num.natAbs < 4) ∨ (1 < c.den ∧ c.den < 4)) :
    PrimitiveRadix c := by
  refine ⟨hc, ?_⟩
  intro d _ k hk he
  rw [← he, Rat.num_pow, Int.natAbs_pow, Rat.den_pow] at small
  exact small.elim (noSmallPower hk) (noSmallPower hk)

theorem prim2 : PrimitiveRadix 2 := primitiveOfSmall (by decide) (by decide)

theorem prim92 (i : Fin 92) : PrimitiveRadix (radix i) := by
  have small : ∀ j : Fin 92,
      (1 < (radix j).num.natAbs ∧ (radix j).num.natAbs < 4) ∨
      (1 < (radix j).den ∧ (radix j).den < 4) := by
    decide +kernel
  exact primitiveOfSmall (radix92 i).1 (small i)

#print axioms prim2
#print axioms prim92

end BBP.Formal94

