import C5.AllDimensions
import C5.FiniteRankEstimates
import C5.BinarySurgeryIterate
import C5.GeneralSurgeryPath
import C5.OddFoldTensor
import C5.OddCutWitness
import C5.BorderGrowth
import C5.AmbientTreeUpper
import C5.FiniteTreeSpectralMaximum
import C5.ThinFiveAsymptotic
import C5.OddCycleObstructionTripod
import C5.EuclideanSplit
import C5.OddSpectralStrictActual

/-! Audit entry point for the standalone five-cycle manuscript.
Each declaration below must have a checked proof and a permitted axiom footprint.
A successful import alone does not establish that the list covers the whole manuscript. -/

#print axioms C5Certificate.exact_five_cycle_at_dimension
#print axioms C5CycleRegrouping.c5_finite_rank_estimates
#print axioms C5CycleRegrouping.c5_binary_ordinary_and_border_growth
#print axioms C5CycleSurgery.binary_term_length
#print axioms C5CycleSurgery.binary_expansion_coeff
#print axioms C5CycleSurgery.split_closed_cycle
#print axioms C5CycleSurgery.split_leading_factor
#print axioms C5GeneralCycles.odd_cycle_folded_lower
#print axioms C5Placement.odd_permutation_has_uncut_edge
#print axioms C5GeneralCycles.ambient_tree_spectral_upper
#print axioms C5GeneralCycles.odd_finite_tree_spectral_maximum
#print axioms C5GeneralCycles.rectangular_alpha_eq_half
#print axioms C5GeneralCycles.actual_c5_rectangular_surgery_upper
#print axioms C5Placement.odd_cycle_proposition_7_1_via_tripod
#print axioms C5Euclidean.fixed_split_scalar
#print axioms C5GeneralCycles.odd_actual_cycle_strict_upper
