import Three

/-! The field formulation and the signed exclusion in Section 21. -/
noncomputable section
namespace BBP.Second
open BBP.Seven BBP.Transform
open BBP.Dimension (u cube_u)
open IntermediateField
set_option maxHeartbeats 650000

theorem u_alg : IsAlgebraic ℚ u := by
  have h : IsIntegral ℚ (u^3) := by
    rw [cube_u]
    have hint : IsIntegral ℚ (algebraMap ℚ ℝ 2) := isIntegral_algebraMap
    simpa using hint
  exact (h.of_pow (by decide : 0 < 3)).isAlgebraic

theorem mem_mul {x y : ℝ} (hx : x ∈ cubicSpace) (hy : y ∈ cubicSpace) :
    x*y ∈ cubicSpace := by
  obtain ⟨a,b,c,rfl⟩ := (coordinates _).mp hx
  obtain ⟨d,e,f,rfl⟩ := (coordinates _).mp hy
  refine (coordinates _).mpr ⟨a*d+2*(b*f+c*e),a*e+b*d+2*c*f,a*f+b*e+c*d,?_⟩
  push_cast
  linear_combination -((b:ℝ)*f+c*e+c*f*u)*cube_u

theorem multiplier_field :
    multipliers = (IntermediateField.adjoin ℚ ({u} : Set ℝ) : Set ℝ) := by
  rw [multiplier_space]
  let S : Subalgebra ℚ ℝ := {
    carrier := cubicSpace
    mul_mem' := fun hx hy => mem_mul hx hy
    add_mem' := fun hx hy => cubicSpace.add_mem hx hy
    algebraMap_mem' := fun q => (coordinates _).mpr ⟨q,0,0,by simp⟩
    zero_mem' := cubicSpace.zero_mem
    one_mem' := (coordinates _).mpr ⟨1,0,0,by simp⟩ }
  ext x
  constructor
  · intro hx
    obtain ⟨a,b,c,rfl⟩ := (coordinates _).mp hx
    let T := IntermediateField.adjoin ℚ ({u} : Set ℝ)
    have hq (q : ℚ) : (q:ℝ) ∈ T := by simp
    have hu : u ∈ T := mem_adjoin_simple_self ℚ u
    exact T.add_mem (T.add_mem (hq a) (T.mul_mem (hq b) hu)) (T.mul_mem (hq c) (T.pow_mem hu 2))
  · intro hx
    change x ∈ (IntermediateField.adjoin ℚ ({u} : Set ℝ)).toSubalgebra at hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic u_alg] at hx
    have h : Algebra.adjoin ℚ ({u} : Set ℝ) ≤ S :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr u_member)
    exact h hx

theorem irrational_lifts {x : ℝ} (hx : x ∈ multipliers) (hi : ¬∃ q : ℚ, x=q)
    (N : ℕ) (B : ℚ) :
    Represents x N B ↔ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ N=120*k*m ∧ B=2^(20*k) := by
  rw [multiplier_space] at hx
  rw [irrational_iff hx hi]
  have e (k : ℕ) : (1048576:ℚ)^k = 2^(20*k) := by
    rw [pow_mul,show (2:ℚ)^20=1048576 by norm_num]
  constructor
  · rintro ⟨k,m,hk,hm,rfl,rfl⟩
    exact ⟨k,m,hk,hm,by ring,e k⟩
  · rintro ⟨k,m,hk,hm,rfl,rfl⟩
    exact ⟨k,m,hk,hm,(e k).symm,by ring⟩

theorem signed_sixty {x : ℝ} (h : Represents x 60 (-1024)) : ∃ q : ℚ, x=q := by
  apply (certified_classification h).2
  rintro ⟨k,m,hk,hm,_,he⟩
  have := Nat.mul_pos hk hm
  omega

#print axioms multiplier_field
#print axioms irrational_lifts
#print axioms signed_sixty
end BBP.Second
end

