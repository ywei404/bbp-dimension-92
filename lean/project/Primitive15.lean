import ClassicalRows
import GridSeparate

/-! # BBP and Bellard in the shorter-relation quotients -/
noncomputable section
namespace BBP.Grid
open BBP.Formal94 BBP.SmallKernel BBP.Transform
open scoped Real
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def packed {N : ℕ} (h : 0 < N) (B : ℚ) : (Fin N → ℚ) →ₗ[ℚ] (Fin 120 → ℚ) where
  toFun x i := (B⁻¹)^(i.val/N) * x ⟨i.val%N,Nat.mod_lt _ h⟩
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem packed_array {N : ℕ} (h : 0 < N) (B : ℚ) (A : ℕ → ℚ) :
    packed h B (array N A) = arr (pack B N A) := rfl

theorem kernel8_detect :
    test8 (arr (pack 16 8 z8)) = 60 := by decide +kernel

theorem kernel20_detect :
    testL (arr (pack (-1024) 20 zr)) = 5/2 ∧
    testL (arr (pack (-1024) 20 zi)) = 5/2 ∧
    testR (arr (pack (-1024) 20 zr)) = 5/2 ∧
    testR (arr (pack (-1024) 20 zi)) = -5/2 := by decide +kernel

/-- A nonzero zero vector of length eight survives the quotient. -/
theorem zero8_survives (A : ℕ → ℚ) (h : HasSum (term 1 16 8 A) 0)
    (hne : array 8 A ≠ 0) : (germ 2 4 16 8 A, (0:ℝ)) ∉ generated 8 := by
  intro hg
  have hv := observe8_zero hg
  obtain ⟨a,ha⟩ := (zero8_iff A).mp h
  have he := congrArg (packed (by decide : 0 < 8) 16) ha
  rw [map_smul,packed_array,packed_array] at he
  rw [observe_germ (by decide) rfl,he,map_smul,kernel8_detect,smul_eq_mul] at hv
  have hz : a = 0 := by linarith
  exact hne (by rw [ha,hz,zero_smul])

/-- The two Bellard-grid directions remain independent modulo all shorter inputs. -/
theorem zero20_survives (A : ℕ → ℚ) (h : HasSum (term 1 (-1024) 20 A) 0)
    (hne : array 20 A ≠ 0) : (germ 2 10 (-1024) 20 A, (0:ℝ)) ∉ generated 20 := by
  intro hg
  obtain ⟨hl,hr⟩ := observe20_zero hg
  obtain ⟨a,b,ha⟩ := (zero20_iff A).mp h
  have he := congrArg (packed (by decide : 0 < 20) (-1024)) ha
  simp only [map_add,map_smul,packed_array] at he
  obtain ⟨u,v,w,z⟩ := kernel20_detect
  rw [observe_germ (by decide) rfl,he,map_add,map_smul,map_smul,u,v,
    smul_eq_mul,smul_eq_mul] at hl
  rw [observe_germ (by decide) rfl,he,map_add,map_smul,map_smul,w,z,
    smul_eq_mul,smul_eq_mul] at hr
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  exact hne (by rw [ha,ha0,hb0,zero_smul,zero_smul,add_zero])

def BBP8 : Assertion := (germ 2 4 16 8 bbp,1)
def Bellard20 : Assertion := (germ 2 10 (-1024) 20 bellard,1)

theorem bbp_detect : observe test8 BBP8 = 240 := by
  rw [BBP8,observe_germ (by decide) rfl]
  decide +kernel

theorem bellard_detect : observe testL Bellard20 = 10 := by
  rw [Bellard20,observe_germ (by decide) rfl]
  decide +kernel

theorem bbp_primitive : BBP8 ∉ generated 8 := by
  intro h
  have he := observe8_zero h
  rw [bbp_detect] at he
  norm_num at he

theorem bellard_primitive : Bellard20 ∉ generated 20 := by
  intro h
  have he := (observe20_zero h).1
  rw [bellard_detect] at he
  norm_num at he

theorem bbp_input : BBP8 ∈ generated 20 :=
  Submodule.subset_span ⟨2,4,16,8,bbp,prim2,by decide,by norm_num,by norm_num,
    by decide,by decide,rfl,isAlgebraic_one,by change HasSum _ (1*Real.pi); rw [one_mul]; exact bbp_sum⟩

theorem bellard_input : Bellard20 ∈ generated 21 :=
  Submodule.subset_span ⟨2,10,-1024,20,bellard,prim2,by decide,by norm_num,by norm_num,
    by decide,by decide,rfl,isAlgebraic_one,by change HasSum _ (1*Real.pi); rw [one_mul]; exact bellard_sum⟩

theorem independent_mod_shorter (a b : ℚ) (h : a • BBP8 + b • Bellard20 ∈ generated 8) :
    a = 0 ∧ b = 0 := by
  have hx := (observe20_zero (generated_mono (by decide : 8 ≤ 20) h)).1
  rw [map_add,map_smul,map_smul,(observe20_zero bbp_input).1,bellard_detect,
    smul_eq_mul,smul_eq_mul] at hx
  have hb : b = 0 := by linarith
  rw [hb,zero_smul,add_zero] at h
  have hy := observe8_zero h
  rw [map_smul,bbp_detect,smul_eq_mul] at hy
  exact ⟨by linarith,hb⟩

def bbpRelation : relations := ⟨BBP8,generated_true _ bbp_input⟩
def bellardRelation : relations := ⟨Bellard20,generated_true _ bellard_input⟩

theorem bbp_class : (presentation 8).mkQ bbpRelation ≠ 0 := by
  intro h
  have hm : bbpRelation ∈ presentation 8 := (Submodule.Quotient.mk_eq_zero (presentation 8)).mp h
  exact bbp_primitive hm

theorem bellard_class : (presentation 20).mkQ bellardRelation ≠ 0 := by
  intro h
  have hm : bellardRelation ∈ presentation 20 := (Submodule.Quotient.mk_eq_zero (presentation 20)).mp h
  exact bellard_primitive hm

theorem classes_independent :
    LinearIndependent ℚ ![(presentation 8).mkQ bbpRelation,
      (presentation 8).mkQ bellardRelation] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  change c 0 • (presentation 8).mkQ bbpRelation +
    c 1 • (presentation 8).mkQ bellardRelation = 0 at hc
  rw [← map_smul,← map_smul,← map_add] at hc
  have h := independent_mod_shorter (c 0) (c 1)
    ((Submodule.Quotient.mk_eq_zero (presentation 8)).mp hc)
  fin_cases i
  · exact h.1
  · exact h.2

#print axioms kernel8_detect
#print axioms kernel20_detect
#print axioms zero8_survives
#print axioms zero20_survives
#print axioms bbp_primitive
#print axioms bellard_primitive
#print axioms bbp_class
#print axioms bellard_class
#print axioms classes_independent
end BBP.Grid
end
