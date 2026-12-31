import PeriodNumberField
import PeriodSpan
import PeriodConcrete

/-! Joint verification of Sections 22 and 23.

The three routes below retain their assumptions as explicit parameters.
Printing a theorem's axiom list does not remove its hypotheses.
-/

#check BBP.Period.Family.from_finite_injectivity
#check BBP.Period.Family.classification_of_preprint
#check BBP.Period.Family.from_relative_pairs
#print BBP.Period.Conclusion

#print axioms BBP.Period.GridData.canonical
#print axioms BBP.Period.GridData.finite_field
#print axioms BBP.Period.GridData.weight_in_field
#print axioms BBP.Period.linear_iff_injective
#print axioms BBP.Period.RationalModel.descent
#print axioms BBP.Period.Frame.variation
#print axioms BBP.Period.GridData.test_C
#print axioms BBP.Period.GridData.test_Z
#print axioms BBP.Period.GridData.bridge
#print axioms BBP.Period.GridData.obstruction
#print axioms BBP.Period.local_bridge
#print axioms BBP.Period.numerical_iff
#print axioms BBP.Period.dimension_three
#print axioms BBP.Period.rational_primitive
#print axioms BBP.Period.irrational_primitive
#print axioms BBP.Period.irrational_all
#print axioms BBP.Period.quadratic_obstruction
#print axioms BBP.Period.conditional_classification
#print axioms BBP.Period.Family.from_finite_injectivity
#print axioms BBP.Period.Family.classification_of_preprint
#print axioms BBP.Geometry.smooth_both
#print axioms BBP.Geometry.complex_points
#print axioms BBP.Geometry.Relative.push_chart
#print axioms BBP.Geometry.smooth_pair
#print axioms BBP.Summand.stalk_bijective
#print axioms BBP.Summand.Model.smooth_pair_summand
#print axioms BBP.Summand.System.realizations
#print axioms BBP.Summand.System.filtered_realizations
#print axioms BBP.Period.RelativeData.occurrence
#print axioms BBP.Period.linear_of_direct_orbit
#print axioms BBP.Period.linear_of_twisted_orbit
#print axioms BBP.Period.linear_of_ambient_orbit
#print axioms BBP.Period.Family.linear_of_two_inputs
#print axioms BBP.Period.Family.classification_of_two_inputs
#print axioms BBP.Period.Family.from_relative_pairs

