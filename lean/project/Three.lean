import Classified
import SevenTransport

/-! Exact multiplier space under the two tests and its irrational primitive type. -/
noncomputable section
namespace BBP.Second
open BBP.Seven BBP.Transform
open BBP.Dimension (u cubic_coordinates)
set_option maxHeartbeats 500000

theorem moves : Moves := fun hh hr => transport_family hh hr

variable {N : ℕ} {B : ℚ} {x : ℝ}

theorem certified_classification (h : Represents x N B) : Classified N B x :=
  classification moves h

def multipliers : Set ℝ := {x | ∃ (N : ℕ) (B : ℚ), Represents x N B}

theorem multiplier_space : multipliers = (cubicSpace : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨N,B,h⟩
    exact (certified_classification h).1
  · intro hx
    exact ⟨120,1048576,by decide,by norm_num,common_cubic hx⟩

theorem multiplier_dim : Module.finrank ℚ (Submodule.span ℚ multipliers) = 3 := by
  rw [multiplier_space,Submodule.span_eq]
  exact dimension

theorem irrational_iff (hx : x ∈ cubicSpace) (hi : ¬∃ q : ℚ, x=q) (N : ℕ) (B : ℚ) :
    Represents x N B ↔ Lifts 120 1048576 N B := by
  constructor
  · intro h
    by_contra hf
    exact hi ((certified_classification h).2 hf)
  · intro h
    refine ⟨?_,?_,cubic_sufficiency h hx⟩
    · obtain ⟨k,m,hk,hm,_,rfl⟩ := h
      positivity
    · obtain ⟨k,m,hk,hm,rfl,_⟩ := h
      rw [abs_pow]
      exact one_lt_pow₀ (by norm_num) hk.ne'

theorem irrational_minimal (hx : x ∈ cubicSpace) (hi : ¬∃ q : ℚ, x=q) :
    Minimal (Represents x) N B ↔ N=120 ∧ B=1048576 := by
  have he := irrational_iff hx hi
  have h0 : Represents x 120 1048576 :=
    (he _ _).mpr ⟨1,1,by decide,by decide,by norm_num,by decide⟩
  constructor
  · rintro ⟨hh,hmin⟩
    have hl := (he _ _).mp hh
    have hle : N ≤ 120 := le_of_not_gt fun hn => hmin ⟨_,_,h0,hn,hl⟩
    obtain ⟨k,m,hk,hm,rfl,rfl⟩ := hl
    have hmul : k ≤ k*m := Nat.le_mul_of_pos_right _ hm
    have hk1 : k=1 := by omega
    exact ⟨by omega,by rw [hk1,pow_one]⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨h0,?_⟩
    rintro ⟨L,D,h,hl,_⟩
    obtain ⟨k,m,hk,hm,_,rfl⟩ := (he L D).mp h
    have hm' : 0 < k*m := Nat.mul_pos hk hm
    omega

theorem u_member : u ∈ cubicSpace := (coordinates _).mpr ⟨0,1,0,by simp⟩

theorem u_nonrat : ¬∃ q : ℚ, u=q := by
  rintro ⟨q,hq⟩
  have h := cubic_coordinates (-q) 1 0 (by simp [hq])
  exact one_ne_zero h.2.1

theorem unique_irrational_type :
    (∃ x : ℝ, (¬∃ q : ℚ, x=q) ∧ Minimal (Represents x) N B) ↔ N=120 ∧ B=1048576 := by
  constructor
  · rintro ⟨x,hi,hm⟩
    exact (irrational_minimal (certified_classification hm.1).1 hi).mp hm
  · intro h
    exact ⟨u,u_nonrat,(irrational_minimal u_member u_nonrat).mpr h⟩

#print axioms certified_classification
#print axioms multiplier_space
#print axioms multiplier_dim
#print axioms irrational_iff
#print axioms irrational_minimal
#print axioms unique_irrational_type
end BBP.Second
end

