import KernelValues
import KernelBound
import ShortSums

/-! # Completeness on the dyadic grid of length 120

The six independent algebraic values and the seven independent zero
blocks account for the entire dimension allowed by the modular test. -/

noncomputable section
namespace BBP.SmallKernel
open BBP.Transform Module Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 16384

theorem values_zero (j : Fin 7) : value (2^60) 120 (zeroVec j) = 0 := by
  fin_cases j
  · exact pack_zero (k:=15) (D:=16) (N:=8) (A:=z8)
      (by decide) (by decide) (by norm_num) rfl z8_sum
  · exact pack_zero (k:=6) (D:=-1024) (N:=20) (A:=zr)
      (by decide) (by decide) (by norm_num) rfl zr_sum
  · exact pack_zero (k:=6) (D:=-1024) (N:=20) (A:=zi)
      (by decide) (by decide) (by norm_num) rfl zi_sum
  · exact pack_zero (k:=5) (D:=4096) (N:=24) (A:=extra1)
      (by decide) (by decide) (by norm_num) rfl extra1_sum
  · exact pack_zero (k:=5) (D:=4096) (N:=24) (A:=extra2)
      (by decide) (by decide) (by norm_num) rfl extra2_sum
  · exact pack_zero (k:=5) (D:=4096) (N:=24) (A:=extra3)
      (by decide) (by decide) (by norm_num) rfl extra3_sum
  · exact pack_zero (k:=5) (D:=4096) (N:=24) (A:=extra4)
      (by decide) (by decide) (by norm_num) rfl extra4_sum

theorem independent_all : LinearIndependent ℚ vec :=
  vec_independent (values_first root3_sum) values_zero

theorem span_all : Submodule.span ℚ (Set.range vec) = admissible :=
  span_of_bound (values_first root3_sum) values_zero dim_admissible

theorem finrank_admissible : finrank ℚ admissible = 13 := by
  rw [← span_all, finrank_span_eq_card independent_all, Fintype.card_fin]

theorem common_kernel : (value (2^60) 120).ker = Submodule.span ℚ (Set.range zeroVec) := by
  apply le_antisymm
  · intro a ha
    rw [LinearMap.mem_ker] at ha
    have hm : a ∈ admissible := by
      change IsAlgebraic ℚ (value (2^60) 120 a)
      rw [ha]
      exact isAlgebraic_zero
    rw [← span_all,Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c,hc⟩ := hm
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun j => c (Fin.natAdd 6 j),
      (vec_zero_split (values_first root3_sum) values_zero hc ha).2⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact values_zero j

theorem finrank_common_kernel : finrank ℚ (value (2^60) 120).ker = 7 := by
  rw [common_kernel, finrank_span_eq_card zeroVec_independent, Fintype.card_fin]

theorem zero_representation {a : Fin 120 → ℚ} (ha : value (2^60) 120 a = 0) :
    ∃ c : Fin 7 → ℚ, ∑ i, c i • zeroVec i = a := by
  rw [← Submodule.mem_span_range_iff_exists_fun,← common_kernel]
  exact ha

#print axioms independent_all
#print axioms span_all
#print axioms finrank_admissible
#print axioms common_kernel
#print axioms finrank_common_kernel
#print axioms zero_representation
end BBP.SmallKernel
end
