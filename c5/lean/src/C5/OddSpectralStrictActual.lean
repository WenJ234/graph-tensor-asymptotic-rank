import C5.OddSpectralStrict
import C5.OddFoldTensor

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

private theorem rotate_rank_product (K : Type) [Field K] (k : ℕ) :
    cycleProduct (K:=K) k = graphWireTensor K (foldEdges k) := by
  classical
  have F : graphWireTensor K (foldEdges k) =
      ∏ i : Fin (2*k+3), wireAt K i (finRotate _ i) := by
    unfold graphWireTensor foldEdges
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [F,cycleProduct]
  change (∏ i : Fin (2*k+3), wireAt K i (i+1)) =
    ∏ i : Fin (2*k+3), wireAt K i (finRotate _ i)
  simp only [finRotate_succ_apply]

/-- Fin-indexed actual cycle graph tensor, as used throughout the
manuscript, satisfies the strict copositive relaxation bound. -/
theorem odd_actual_cycle_strict_upper (K : Type) [Field K] (k : ℕ) (hk : 1 ≤ k) :
    Real.logb 2 (asymptoticRank (graphWireTensor K (foldEdges k))) <
      (((2*(k+1)+1:ℕ):ℝ)^2) / ((2*(k+1)+2:ℕ):ℝ) := by
  rw [← rotate_rank_product K k]
  exact odd_cycle_strict_spectral_upper (K:=K) k hk

#print axioms odd_actual_cycle_strict_upper
end
end C5GeneralCycles
