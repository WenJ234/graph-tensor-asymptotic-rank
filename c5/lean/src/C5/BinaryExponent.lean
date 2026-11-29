import C5.UnconditionalSpectralUpper
import C5.ConcreteCycleLower
import C5.WireCycleRelabel

/-! The two audited inequalities are on the same restriction class, not
merely tensors with similar supports. -/
namespace C5Certificate
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open C5CycleRegrouping
noncomputable section

theorem exact_binary_five_cycle_exponent (K : Type) [Field K] :
    Real.logb 2 (asymptoticRank (binaryCycle K)) = (49 : ℝ) / 12 := by
  apply le_antisymm binary_cycle_upper_unconditional
  have h : (2 : ℝ)^((49 : ℝ)/12) ≤ asymptoticRank (binaryCycle K) := by
    change (2 : ℝ)^((49 : ℝ)/12) ≤ asymptoticRank (fiveChordTensor K)
    rw [asymptoticRank_fiveChordTensor]
    exact concrete_binary_c5_rank_lower K
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hl
  exact hl

#print axioms exact_binary_five_cycle_exponent
end
end C5Certificate
