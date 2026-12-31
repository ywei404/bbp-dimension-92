import KernelBasis

/-! # Dual shift tests for the seven zero blocks

The length-eight constraints detect all zero directions except z8.
The length-twenty constraints detect precisely those outside zr, zi.
All coordinates are normalized before the tests are applied. -/

noncomputable section
namespace BBP.SmallKernel
open Module Finset BBP.Transform
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def zeroVec (j : Fin 7) : Fin 120 → ℚ := vec (Fin.natAdd 6 j)

private def step (B : ℚ) (L : ℕ) (h : L ≤ 114) (j : Fin 6) :
    (Fin 120 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (⟨L+j.val,by omega⟩ : Fin 120) -
    B⁻¹ • LinearMap.proj (⟨j.val,by omega⟩ : Fin 120)

private theorem step_pack {B : ℚ} {L : ℕ} (h : L ≤ 114) (h' : 6 ≤ L)
    (j : Fin 6) (A : ℕ → ℚ) : step B L h j (arr (pack B L A)) = 0 := by
  change pack B L A (L+j.val+1) - B⁻¹ * pack B L A (j.val+1) = 0
  have hj : j.val+1 ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
  have h₁ := pack_at B L A 1 (j.val+1) hj
  have h₀ := pack_at B L A 0 (j.val+1) hj
  simp only [mul_one,← Nat.add_assoc,pow_one] at h₁
  simp only [mul_zero,zero_add,pow_zero,one_mul] at h₀
  rw [h₁,h₀,sub_self]

private def D8 := step 16 8 (by decide)
private def D20 := step (-1024) 20 (by decide)

private def dual8 : Fin 7 → (Fin 120 → ℚ) →ₗ[ℚ] ℚ :=
  ![0,
    (128/5:ℚ) • D8 4 + (32/5:ℚ) • D8 1 - (32/5:ℚ) • D8 3 + (16/5:ℚ) • D8 0 + (64/5:ℚ) • D8 5,
    (-32/5:ℚ) • D8 1 + (64/5:ℚ) • D8 3 - (32/5:ℚ) • D8 0 - (128/5:ℚ) • D8 5,
    (8:ℚ) • D8 3 - (4/3:ℚ) • D8 0 - (16/3:ℚ) • D8 2 + (16/3:ℚ) • D8 5,
    (-16/3:ℚ) • D8 0 - (32/3:ℚ) • D8 2,
    (-16/3:ℚ) • D8 3 - (8/3:ℚ) • D8 0 + (32/3:ℚ) • D8 2 + (32/3:ℚ) • D8 5,
    (-16/3:ℚ) • D8 3 + (8/3:ℚ) • D8 0 + (32/3:ℚ) • D8 5]

private def dual20 : Fin 7 → (Fin 120 → ℚ) →ₗ[ℚ] ℚ :=
  ![(-3072/5:ℚ) • D20 1 - (4096/5:ℚ) • D20 3 - (7168/15:ℚ) • D20 0 -
      (14336/15:ℚ) • D20 2 - (4096/5:ℚ) • D20 4, 0, 0,
    (1024/5:ℚ) • D20 1 - (2048/5:ℚ) • D20 3 + (512/5:ℚ) • D20 0 +
      (1024/5:ℚ) • D20 2 - (2048/5:ℚ) • D20 4,
    (1024/3:ℚ) • D20 0 + (2048/3:ℚ) • D20 2,
    (1024/3:ℚ) • D20 0 - (2048/3:ℚ) • D20 2 - (4096/3:ℚ) • D20 4,
    (-4096/3:ℚ) • D20 4]

private theorem dual8_ok : ∀ i j : Fin 7, dual8 i (zeroVec j) =
    if i = j ∧ i ≠ 0 then 1 else 0 := by decide +kernel

private theorem dual20_ok : ∀ i j : Fin 7, dual20 i (zeroVec j) =
    if i = j ∧ i ≠ 1 ∧ i ≠ 2 then 1 else 0 := by decide +kernel

private theorem dual8_pack (i : Fin 7) (A : ℕ → ℚ) :
    dual8 i (arr (pack 16 8 A)) = 0 := by
  have h (j : Fin 6) : D8 j (arr (pack 16 8 A)) = 0 := step_pack _ (by decide) j A
  fin_cases i <;> simp [dual8, h]

private theorem dual20_pack (i : Fin 7) (A : ℕ → ℚ) :
    dual20 i (arr (pack (-1024) 20 A)) = 0 := by
  have h (j : Fin 6) : D20 j (arr (pack (-1024) 20 A)) = 0 := step_pack _ (by decide) j A
  fin_cases i <;> simp [dual20, h]

theorem coeff8_zero {c : Fin 7 → ℚ} {A : ℕ → ℚ}
    (h : ∑ j, c j • zeroVec j = arr (pack 16 8 A))
    (i : Fin 7) (hi : i ≠ 0) : c i = 0 := by
  have he := congrArg (dual8 i) h
  simpa [map_sum, map_smul, dual8_ok, dual8_pack, hi] using he

theorem coeff20_zero {c : Fin 7 → ℚ} {A : ℕ → ℚ}
    (h : ∑ j, c j • zeroVec j = arr (pack (-1024) 20 A))
    (i : Fin 7) (hi : i ≠ 1) (hi' : i ≠ 2) : c i = 0 := by
  have he := congrArg (dual20 i) h
  simpa [map_sum, map_smul, dual20_ok, dual20_pack, hi, hi'] using he

theorem zeroVec_independent : LinearIndependent ℚ zeroVec := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  by_cases hi : i = 0
  · subst i
    have he := congrArg (dual20 0) hc
    simpa [map_sum, map_smul, dual20_ok] using he
  have he := congrArg (dual8 i) hc
  simpa [map_sum, map_smul, dual8_ok, hi] using he

#print axioms coeff8_zero
#print axioms coeff20_zero
#print axioms zeroVec_independent
end BBP.SmallKernel
end
