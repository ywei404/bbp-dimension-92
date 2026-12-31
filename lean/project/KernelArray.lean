import PrincipalData

/-! # Signed rational blocks as linear maps

The input to a fixed grid evaluation is a vector of length N including
the printed prefactor. The result is the real multiplier of π. The
definition is independent of any algebraicity hypothesis. -/

noncomputable section
namespace BBP.SmallKernel
open BBP.Transform BBP.Formal94 BBP.Full Finset Module Real

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def array (N : ℕ) (A : ℕ → ℚ) : Fin N → ℚ := fun i => A (i.val+1)

abbrev arr := array 120

def extend {N : ℕ} (a : Fin N → ℚ) (j : ℕ) : ℚ :=
  if hj : j-1 < N then a ⟨j-1,hj⟩ else 0

theorem extend_at {N : ℕ} (a : Fin N → ℚ) (i : Fin N) :
    extend a (i.val+1) = a i := by simp [extend]

theorem array_extend {N : ℕ} (a : Fin N → ℚ) : array N (extend a) = a :=
  funext (extend_at a)

theorem extend_array {N j : ℕ} {A : ℕ → ℚ} (hj : j ∈ Icc 1 N) :
    extend (array N A) j = A j := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  simp only [extend,dite_eq_left (by omega : j-1 < N),array,Nat.sub_add_cancel h₁]

def value (B : ℚ) (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] ℝ where
  toFun a := ∑ j ∈ Icc 1 N, extend a j • BBP.Upper.column B N j
  map_add' := by
    intro a b
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N), Pi.add_apply,add_smul]
  map_smul' := by
    intro q a
    rw [RingHom.id_apply,smul_sum]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N), Pi.smul_apply, smul_assoc]

theorem value_sum {B : ℚ} {N : ℕ} (hb : 1 < |B|) (A : ℕ → ℚ) :
    HasSum (term 1 B N A) (value B N (array N A) * π) := by
  let f (j n : ℕ) : ℝ := (B:ℝ)⁻¹ ^ n / ((N*n+j:ℕ):ℝ)
  have hg : Summable (fun n : ℕ => ((B:ℝ)⁻¹)^n) := by
    apply summable_geometric_of_norm_lt_one
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  have hf (j : ℕ) (hj : j ∈ Icc 1 N) : Summable (f j) := by
    refine Summable.of_norm_bounded hg.norm fun n => ?_
    unfold f
    rw [norm_div]
    apply div_le_self (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ N*n+j by have := (mem_Icc.mp hj).1; omega)
  have he : value B N (array N A)*π = ∑ j ∈ Icc 1 N, (A j:ℝ) * ∑' n, f j n := by
    change (∑ j ∈ Icc 1 N, extend (array N A) j • BBP.Upper.column B N j) * π = _
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [extend_array hj]
    simp only [BBP.Upper.column,f,Rat.smul_def,mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [he]
  refine (hasSum_sum (s := Icc 1 N)
    (fun j hj => (hf j hj).hasSum.mul_left (A j:ℝ))).congr_fun ?_
  intro n
  rw [term,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [pow_one]
  ring

theorem value_iff {B : ℚ} {N : ℕ} {A : ℕ → ℚ} {x : ℝ} (hb : 1 < |B|) :
    value B N (array N A) = x ↔ HasSum (term 1 B N A) (x*π) := by
  have h := value_sum (N:=N) hb A
  constructor
  · intro e
    rwa [← e]
  · intro hs
    exact mul_right_cancel₀ Real.pi_ne_zero (h.unique hs)

def admissible : Submodule ℚ (Fin 120 → ℚ) where
  carrier := {v | IsAlgebraic ℚ (value (2^60) 120 v)}
  zero_mem' := by simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0:ℝ))
  add_mem' := by
    intro a b ha hb
    change IsAlgebraic ℚ (value _ _ (a+b))
    rw [map_add]
    exact IsAlgebraic.add ha hb
  smul_mem' := by
    intro q a ha
    change IsAlgebraic ℚ (value _ _ (q • a))
    rw [map_smul]
    exact IsAlgebraic.smul ha q

theorem mem_admissible_iff (A : ℕ → ℚ) :
    arr A ∈ admissible ↔ ∃ x : ℝ, IsAlgebraic ℚ x ∧ HasSum (term 1 (2^60) 120 A) (x*π) := by
  constructor
  · exact fun h => ⟨_,h,value_sum (by norm_num) A⟩
  · rintro ⟨x,hx,hs⟩
    change IsAlgebraic ℚ (value (2^60) 120 (arr A))
    rw [(value_iff (by norm_num)).mpr hs]
    exact hx

theorem pack_sum {D : ℚ} {N k : ℕ} {A : ℕ → ℚ} {x : ℝ}
    (hk : 0 < k) (hn : 0 < N) (hs : HasSum (term 1 D N A) x) :
    HasSum (term 1 (D^k) (k*N) (pack D N A)) x := by
  rw [funext (pack_term 1 D hn A k)]
  exact group_hasSum hk hs

theorem ref_value :
    value (2^60) 120 (arr (pack (-4) 4 (num 1))) = 1 := by
  have hs : HasSum (term 1 (-4) 4 (num 1)) (rows 1 * π) := has92 1
  rw [value2] at hs
  apply (value_iff (by norm_num)).mpr
  rw [show (2:ℚ)^60 = (-4)^30 by norm_num]
  exact pack_sum (k:=30) (by decide) (by decide) hs

#print axioms value_sum
#print axioms mem_admissible_iff
#print axioms ref_value

end BBP.SmallKernel
end