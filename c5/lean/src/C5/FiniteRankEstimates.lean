import C5.OrdinaryEstimates
import C5.KoszulClose

namespace C5CycleRegrouping
open Lemmata.TensorRank Lemmata.TensorRank.Tensor

/-- Both single-copy intervals in §6.2, on the paper's binary five-cycle. -/
theorem c5_finite_rank_estimates (F : Type) [Field F] [Infinite F] :
    (28 ≤ rank (c5BinaryCoeff F) ∧ rank (c5BinaryCoeff F) ≤ 31) ∧
    (24 ≤ affineBorderRank (c5BinaryCoeff F) ∧ affineBorderRank (c5BinaryCoeff F) ≤ 31) := by
  refine ⟨?_, C5Koszul.c5_affineBorderRank_ge_24 F, ?_⟩
  · exact c5_binary_ordinary_bounds F
  · exact c5_binary_border_upper F

#print axioms c5_finite_rank_estimates
end C5CycleRegrouping
