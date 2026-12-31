import ForceSeries

/-! # The space of admissible numerators in Section 6.1 -/

noncomputable section
namespace BBP.Forced
open Polynomial Module
set_option maxHeartbeats 1200000

/-- All products DQ of degree below 24, parametrized by their quotients. -/
def multiply (D : ℚ[X]) : degreeLT ℚ (24 - D.natDegree) →ₗ[ℚ] ℚ[X] :=
  (LinearMap.mulLeft ℚ D).comp (degreeLT ℚ (24 - D.natDegree)).subtype

def candidates (D : ℚ[X]) : Submodule ℚ ℚ[X] := LinearMap.range (multiply D)

variable {D H : ℚ[X]}

theorem dimension (hn : D ≠ 0) :
    finrank ℚ (candidates D) = 24 - D.natDegree := by
  have hi : Function.Injective (multiply D) := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ hn h)
  change finrank ℚ (LinearMap.range (multiply D)) = _
  rw [LinearMap.finrank_range_of_inj hi, (degreeLTEquiv ℚ _).finrank_eq, finrank_pi,
    Fintype.card_fin]

theorem mem_candidates (hn : D ≠ 0) : H ∈ candidates D ↔ D ∣ H ∧ H.degree < 24 := by
  have eq : ∀ Q : ℚ[X], Q ∈ degreeLT ℚ (24 - D.natDegree) ↔ (D*Q).degree < 24 := by
    intro Q
    rw [mem_degreeLT]
    by_cases hz : Q = 0
    · simp [hz]
      exact WithBot.bot_lt_coe (24:ℕ)
    rw [degree_eq_natDegree hz,degree_eq_natDegree (mul_ne_zero hn hz),natDegree_mul hn hz]
    change (↑Q.natDegree : WithBot ℕ) < ↑(24 - D.natDegree) ↔
      (↑(D.natDegree + Q.natDegree) : WithBot ℕ) < ↑(24:ℕ)
    exact_mod_cast (show Q.natDegree < (24 - D.natDegree) ↔
      D.natDegree + Q.natDegree < 24 by omega)
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨⟨Q,rfl⟩,(eq Q).mp Q.property⟩
  · rintro ⟨⟨Q,rfl⟩,hq⟩
    exact ⟨⟨Q,(eq Q).mpr hq⟩,rfl⟩

/-- A single retained residue. The target x is not restricted to the
trigonometric targets used in the three examples. -/
def Retained (d : ℕ) (c : ℚ) (H : ℚ[X]) : Prop :=
  ∃ (ν : ℕ) (A : ℕ → ℚ) (x : ℝ),
    numerator (d*24) A = X^ν * H.comp (X^d) ∧ IsAlgebraic ℚ (x:ℂ) ∧
    HasSum (BBP.Transform.term 1 (c^12) (d*24) A) (x * Real.pi)

theorem Retained.dvd {d p : ℕ} {c : ℚ} {f : ℚ[X]}
    (h : Retained d c H) (hd : 0 < d*24) (hb : 1 < |c^12|)
    (hm : f.Monic) (hi : Irreducible f) (hf : f ∣ X^24 - C (c^12))
    (hp : p.Prime) (hpN : ¬ p ∣ d*24) (hpB : ¬ p ∣ (c^12).num.natAbs)
    (hpD : ¬ p ∣ (c^12).den) (hp1 : p ∣ (f.eval 1).num.natAbs) :
    f ∣ H := by
  obtain ⟨ν,A,x,hA,hx,hs⟩ := h
  exact forced_factors_of_sum hd hb rfl hA hm hi hf hp hpN hpB hpD hp1 hx hs

#print axioms dimension
#print axioms mem_candidates
#print axioms Retained.dvd

end BBP.Forced
end
