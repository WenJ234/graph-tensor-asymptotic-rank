import C5RankBridge

namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators

/-- The grouped tensor's square leg can be used as the first input in a
2-by-2 times 2-by-m rectangular multiplication. -/
theorem rectangle_rotate (F : Type*) [Field F] (q m : ℕ) :
    tensorRank (matrixTensor F q m q) ≤ tensorRank (matrixTensor F m q q) := by
  classical
  obtain ⟨a,b,c,h⟩ := rankAtMost_tensorRank (matrixTensor F m q q)
  apply tensorRank_le_of_rankAtMost
  refine ⟨c,a,b,?_⟩
  funext x y z
  have hc := congrFun (congrFun (congrFun h y) z) x
  have he : matrixTensor F q m q x y z = matrixTensor F m q q y z x := by
    simp only [matrixTensor, Tensor.matrixCoefficients]
    congr 1
    exact propext (by aesop)
  rw [he,hc]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Tensor.rankOne]
  ring

#print axioms rectangle_rotate
end C5CycleRegrouping
