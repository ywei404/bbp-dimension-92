import Mathlib
import ProjectionFamily21
-- ThreeSharpAfter.lean
/-!
# Closing the dyadic estimate and the four-space classification

The analytic, support and rank tests are applied to the same 322 grids.
The deduction for each grid uses the very quotient supplying the
reduced column equations. Only the resulting scalar estimate is needed
by the classification theorem proved in ThreeSharp.
-/
noncomputable section
namespace BBP.Upper.Sheets
open BBP.Upper.Endpoint BBP.Upper.QReduction BBP.Upper.QReduction.Projections
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem sharpUpper21 : Estimate (BBP.Dimension.family 2) 80 := by
  have h := apply_table (Or.inl ⟨rfl,rfl⟩) test21 checks21 image21 degree21
    (equations21 matches21) (deduction21 all_high_zeros)
  norm_num at h
  exact h

#print axioms sharpUpper21
end BBP.Upper.Sheets

namespace BBP.Dimension
open Module BBP.Upper.Sheets

theorem dimension21 : finrank ℚ ↥(family 2) = 80 :=
  Nat.le_antisymm sharpUpper21.2 dyadic_lower_after_three

theorem four_exact :
    finrank ℚ ↥(family 2) = 80 ∧ finrank ℚ ↥(family 3) = 9 ∧
    finrank ℚ ↥(family (3/2)) = 5 ∧ finrank ℚ ↥(family (4/3)) = 1 :=
  ⟨dimension21,three_exact⟩

theorem global_dimension_92 : finrank ℚ ↥globalSpace = 92 :=
  (classification_iff_dyadic_bound.mpr sharpUpper21.2).1

#print axioms dimension21
#print axioms four_exact
#print axioms global_dimension_92
end BBP.Dimension

namespace BBP.Upper.QReduction.Projections

theorem dimensions : BBP.Dimension.Classification92 :=
  BBP.Dimension.classification_iff_dyadic_bound.mpr BBP.Upper.Sheets.sharpUpper21.2

#print axioms dimensions
end BBP.Upper.QReduction.Projections
end

#eval Lean.versionString
#check True.intro
