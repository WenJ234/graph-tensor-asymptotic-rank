import C5.BorderGrowth
import C5.FiniteUpper
import C5.ShitovCoordinate

namespace C5CycleRegrouping
open Lemmata.TensorRank.Tensor

/-- The paper's single-copy ordinary rank interval on precisely the same
coefficient model as its asymptotic theorem. -/
theorem c5_binary_ordinary_bounds (F : Type) [Field F] [Infinite F] :
    28 ≤ rank (c5BinaryCoeff F) ∧ rank (c5BinaryCoeff F) ≤ 31 := by
  rw [← GraphTensorVerification.coefficient_rank_agreement]
  constructor
  · exact C5Shitov.binary_cycle_rank_ge_28 F
  · exact binary_cycle_rank_le_31 F

theorem c5_binary_border_upper (F : Type) [Field F] :
    affineBorderRank (c5BinaryCoeff F) ≤ 31 := by
  apply (affineBorderRank_le_rank _).trans
  rw [← GraphTensorVerification.coefficient_rank_agreement]
  exact binary_cycle_rank_le_31 F

#print axioms c5_binary_ordinary_bounds
#print axioms c5_binary_border_upper
end C5CycleRegrouping
