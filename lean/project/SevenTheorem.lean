import RationalProjection
import SevenLift

/-! Exact signed classification of the certified nonzero rational target. -/
noncomputable section
namespace BBP.Second
open BBP.Seven BBP.Transform
def Represents (x : ℝ) (N : ℕ) (B : ℚ) : Prop := 0 < N ∧ 1 < |B| ∧ Carried N B (x:ℂ)

theorem rational_iff {q : ℚ} (hq : q ≠ 0) (N : ℕ) (B : ℚ) :
    Represents q N B ↔ Supplied N B := by
  unfold Represents
  rw [Complex.ofReal_ratCast]
  constructor
  · rintro ⟨hn,hb,h⟩
    exact rational_necessity hn hb hq h
  intro h
  refine ⟨?_,?_,rational_sufficiency h q⟩
  · obtain ⟨i,k,m,hk,hm,_,rfl⟩ := h
    exact mul_pos (mul_pos hk hm) (lt_of_lt_of_le (by decide) (specs i).1)
  obtain ⟨i,k,m,hk,_,rfl,_⟩ := h
  rw [abs_pow]
  exact one_lt_pow₀ (specs i).2.2 hk.ne'

theorem seven_types {q : ℚ} (hq : q ≠ 0) (N : ℕ) (B : ℚ) :
    Minimal (Represents q) N B ↔
      (N,B) ∈ ([(6,64),(8,16),(12,729),(12,4096/729),(24,531441/4096),(12,-64),(20,-1024)] :
        List (ℕ × ℚ)) :=
  (minimal_iff (rational_iff hq) N B).trans (numerical N B)

#print axioms rational_iff
#print axioms seven_types
end BBP.Second
end

