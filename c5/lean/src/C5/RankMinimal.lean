import C5RankBridge

namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators

theorem nonzero_first_factors {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]
    (T : Tensor F X Y Z) :
    ∃ a : Fin (tensorRank T) → X → F, ∃ b : Fin (tensorRank T) → Y → F,
    ∃ c : Fin (tensorRank T) → Z → F,
      (T = fun x y z => ∑ i, Tensor.rankOne (a i) (b i) (c i) x y z) ∧
        ∀ i, ∃ x, a i x ≠ 0 := by
  classical
  have h := rankAtMost_tensorRank T
  generalize hr : tensorRank T = r at h ⊢
  obtain ⟨a,b,c,h⟩ := h
  revert a b c
  cases r with
  | zero =>
      intro a b c h
      exact ⟨a,b,c,h,fun i => Fin.elim0 i⟩
  | succ n =>
      intro a b c h
      refine ⟨a,b,c,h,fun i => ?_⟩
      by_contra! hi
      have d : Tensor.RankAtMost T n := by
        refine ⟨fun j => a (i.succAbove j), fun j => b (i.succAbove j),
          fun j => c (i.succAbove j), ?_⟩
        funext x y z
        rw [congrFun (congrFun (congrFun h x) y) z, Fin.sum_univ_succAbove _ i]
        simp [Tensor.rankOne,hi]
      have hd := tensorRank_le_of_rankAtMost d
      omega

#print axioms nonzero_first_factors
end C5CycleRegrouping
