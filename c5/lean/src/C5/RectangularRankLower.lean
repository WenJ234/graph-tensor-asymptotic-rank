import OAI.LinearAlgebra.SpectralBooks.ExactExponent
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-! The imported exact rectangular arithmetic exponent forces a lower bound
on every fixed-rank decomposition at integer base n, not just a limit. -/
namespace C5Certificate
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators

private theorem rankLE_matrix (F : Type*) [Field F] (n : ℕ) :
    OAI.LinearAlgebra.MatrixExponent.Rectangle.RankLE F n n (n^3) (tensorRank (matrixTensor F (n^3) n n)) := by
  classical
  obtain ⟨a,b,c,h⟩ := rankAtMost_tensorRank (matrixTensor F (n^3) n n)
  refine ⟨a,b,fun l x => c l (x.2,x.1),?_⟩
  intro x y z
  have hh := congrFun (congrFun (congrFun h x) y) (z.2,z.1)
  simpa only [Tensor.rankOne, Tensor.matrixCoefficients, eq_comm, and_comm, and_left_comm,
    and_assoc] using hh.symm

private theorem side_three (n : ℕ) : OAI.LinearAlgebra.MatrixExponent.Rectangle.side n 3 = n^3 := by
  unfold OAI.LinearAlgebra.MatrixExponent.Rectangle.side
  have hp : (n : ℝ) ^ (3 : ℝ) = ((n^3 : ℕ):ℝ) := by
    calc
      (n:ℝ)^(3:ℝ) = (n:ℝ)^((3:ℕ):ℝ) := by norm_num
      _ = (n:ℝ)^(3:ℕ) := Real.rpow_natCast _ _
      _ = ((n^3:ℕ):ℝ) := (Nat.cast_pow (α := ℝ) n 3).symm
  exact (congrArg (fun z : ℝ => ⌈z⌉₊) hp).trans (Nat.ceil_natCast _)

theorem rectangular_rank_lower (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)^((49 : ℝ)/12) ≤ (tensorRank (matrixTensor F (n^3) n n) : ℝ) := by
  apply le_of_not_gt
  intro hh
  let r := tensorRank (matrixTensor F (n^3) n n)
  let s := OAI.LinearAlgebra.MatrixExponent.Rectangle.side n
  have hr : OAI.LinearAlgebra.MatrixExponent.Rectangle.RankLE F (s 1) (s 1) (s 3) r := by
    simpa only [s, OAI.LinearAlgebra.MatrixExponent.Rectangle.side_one, side_three]
      using rankLE_matrix F n
  have hu := OAI.LinearAlgebra.MatrixExponent.Rectangle.exponent_lt_of_rank (a := (1:ℝ)) (b := (1:ℝ)) (c := (3:ℝ))
    (by norm_num) (by norm_num) (by norm_num) hn hr hh
  have he : OAI.LinearAlgebra.MatrixExponent.Rectangle.exponent F 1 1 3 = (49:ℝ)/12 := by
    rw [← OAI.LinearAlgebra.MatrixExponent.Integral.agreement F (by norm_num) (by norm_num) (by norm_num),
      ← formalOmega_eq_integral F 3 1 1, rectangular_exponent]
    norm_num
  rw [he] at hu
  exact (lt_irrefl _ hu)

#print axioms rectangular_rank_lower
end C5Certificate
