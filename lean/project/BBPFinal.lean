import AbelLattice
import BBPPeriod
import CatalogueAudit
import DegreeAudit
import ForceComplete
import OrderIff
import PlaneFinish
import Section13

/-! # The combined verification of the BBP manuscript

The period and geometric hypotheses in the last three statements are
explicit parameters. The order-one theorem and the individual evaluations
are independent of them. The numerical catalogue is audited separately.
-/

#check BBP.Forced.forced_factors
#check BBP.Forced.forced_factors_of_sum
#check BBP.Forced.three_complete
#check BBP.Forced.shift_basis
#check BBP.Forced.exact_projection
#check BBP.Forced.three_applications
#check BBP.Forced.degree_dimension_table
#check BBP.Forced.complement_values
#check BBP.Forced.dyadic_expansion
#check BBP.Prime13.prime_orders
#check BBP.Prime13.no_high_signed
#check BBP.Prime13.fourRadices_complete
#check BBP.Dimension.four_exact
#check BBP.Dimension.global_dimension_92
#check BBP.Plane.no_seventh
#check BBP.Formal94.formal_and_evaluated
#check BBP.Grid.two_lengths
#check BBP.Pairs.paired_classification
#check BBP.Evaluations.degree_two_catalogue
#check BBP.Abel.logs_exist
#check BBP.Abel.reflect
#check BBP.Abel.inv
#check BBP.Abel.pent
#check BBP.Pent.finite_certificate
#check BBP.Pent.certificate34
#check BBP.Abel.first_moment
#check BBP.Abel.third_moment
#check BBP.Abel.cancellation
#check BBP.Abel.lattice
#check BBP.Abel.exact_values
#check BBP.Abel.select_integer
#check BBP.Abel.printed_enclosures
#check BBP.Second.thirteen
#check BBP.Second.multiplier_dim
#check BBP.Second.seven_types
#check BBP.Second.unique_irrational_type
#check BBP.Period.Family.from_finite_injectivity
#check BBP.Period.Family.classification_of_preprint
#check BBP.Period.Family.from_relative_pairs

#print axioms BBP.Forced.forced_factors
#print axioms BBP.Forced.forced_factors_of_sum
#print axioms BBP.Forced.three_complete
#print axioms BBP.Forced.shift_basis
#print axioms BBP.Forced.exact_projection
#print axioms BBP.Forced.three_applications
#print axioms BBP.Forced.degree_dimension_table
#print axioms BBP.Forced.complement_values
#print axioms BBP.Forced.dyadic_expansion
#print axioms BBP.Prime13.prime_orders
#print axioms BBP.Prime13.no_high_signed
#print axioms BBP.Prime13.fourRadices_complete
#print axioms BBP.Dimension.four_exact
#print axioms BBP.Dimension.global_dimension_92
#print axioms BBP.Plane.no_seventh
#print axioms BBP.Formal94.formal_and_evaluated
#print axioms BBP.Grid.two_lengths
#print axioms BBP.Pairs.paired_classification
#print axioms BBP.Evaluations.degree_two_catalogue
#print axioms BBP.Abel.logs_exist
#print axioms BBP.Abel.reflect
#print axioms BBP.Abel.inv
#print axioms BBP.Abel.pent
#print axioms BBP.Pent.finite_certificate
#print axioms BBP.Pent.certificate34
#print axioms BBP.Abel.first_moment
#print axioms BBP.Abel.third_moment
#print axioms BBP.Abel.cancellation
#print axioms BBP.Abel.lattice
#print axioms BBP.Abel.exact_values
#print axioms BBP.Abel.select_integer
#print axioms BBP.Abel.printed_enclosures
#print axioms BBP.Second.thirteen
#print axioms BBP.Second.multiplier_dim
#print axioms BBP.Second.seven_types
#print axioms BBP.Second.unique_irrational_type
#print axioms BBP.Period.Family.from_finite_injectivity
#print axioms BBP.Period.Family.classification_of_preprint
#print axioms BBP.Period.Family.from_relative_pairs
