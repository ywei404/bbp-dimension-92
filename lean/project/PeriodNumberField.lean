import PeriodTests

/-! The grid field can be chosen independently of the multiplier.
The uniform external hypothesis uses only positive grids. -/
noncomputable section
namespace BBP.Period.GridData
open BBP.Second
variable {N : ℕ} {B : ℚ}

def canonical (hn : 0 < N) (hb : 1 < B) : GridData N B where
  hn := hn
  hb := hb.trans_le (le_abs_self _)
  z := (Complex.exp (2*Real.pi*Complex.I/N))⁻¹
  r := ((((B:ℝ)⁻¹)^((N:ℝ)⁻¹):ℝ):ℂ)
  root := (Complex.isPrimitiveRoot_exp N hn.ne').inv
  power := by
    have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith)
    rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (B:ℝ)⁻¹),
        inv_mul_cancel₀ (by positivity),Real.rpow_one,Complex.ofReal_inv,Complex.ofReal_ratCast]

variable (g : GridData N B)

def field : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g.node)

theorem finite_field : FiniteDimensional ℚ g.field := by
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨j,rfl⟩
  exact (node_alg g.hn g.root g.power j).isIntegral

theorem in_field (j : Fin N) : g.node j ∈ g.field :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)

theorem weight_in_field (A : ℕ → ℚ) (j : Fin N) :
    weights N A g.r g.z j ∈ g.field := by
  apply g.field.sum_mem
  intro k _
  have hq : (A k:ℂ)/(N:ℂ) ∈ g.field := by
    simpa using g.field.algebraMap_mem (A k/N)
  exact g.field.mul_mem hq (g.field.pow_mem (g.field.inv_mem (g.in_field j)) k)

#print axioms canonical
#print axioms finite_field
#print axioms weight_in_field
end BBP.Period.GridData
end

