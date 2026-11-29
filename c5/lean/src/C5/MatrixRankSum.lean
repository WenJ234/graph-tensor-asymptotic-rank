import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace C5Koszul
open scoped BigOperators
variable {F I J A : Type*} [Field F] [Fintype I] [Fintype J]

theorem matrix_rank_add_le (M N : Matrix I J F) :
    (M + N).rank ≤ M.rank + N.rank := by
  classical
  change Module.finrank F (LinearMap.range (M + N).mulVecLin) ≤
    Module.finrank F (LinearMap.range M.mulVecLin) +
    Module.finrank F (LinearMap.range N.mulVecLin)
  have hr : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  exact (Submodule.finrank_mono hr).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem matrix_rank_sum_le (s : Finset A) (f : A → Matrix I J F) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

#print axioms matrix_rank_sum_le
end C5Koszul
