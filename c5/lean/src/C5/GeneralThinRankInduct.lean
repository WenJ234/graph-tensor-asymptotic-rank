import C5.GeneralThinRankStep

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.MatrixMultiplication.Foundation
open WheelVerification
open scoped BigOperators
noncomputable section

/-- Tail ports: a wide/wide sequence and then the final wide/thin port. -/
def recursiveThinTail (q r : ℕ) : (k : ℕ) → Fin (2*k+2) → Type
  | 0 => Fin.cons (Fin q × Fin q) (Fin.cons (Fin q × Fin r) Fin.elim0)
  | k+1 => Fin.cons (Fin q × Fin q) (Fin.cons (Fin q × Fin q) (recursiveThinTail q r k))

instance (q r k : ℕ) (i : Fin (2*k+2)) : Fintype (recursiveThinTail q r k i) := by
  induction k with
  | zero =>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => nomatch j)) i
    · exact inferInstanceAs (Fintype (Fin q × Fin q))
    · exact inferInstanceAs (Fintype (Fin q × Fin r))
  | succ k ih =>
    refine Fin.cases ?_ (Fin.cases ?_ ih) i
    · exact inferInstanceAs (Fintype (Fin q × Fin q))
    · exact inferInstanceAs (Fintype (Fin q × Fin q))

/-- Coefficients of the triangle, extended by two wide wires at each
stage. Identifying them with the independent wire product is separate. -/
def recursiveThinCoeff (K : Type) [Field K] (q r : ℕ) :
    (k : ℕ) → (∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i) → K
  | 0 => fun u => thinTriangle (u 0) (u 1) (u 2)
  | k+1 => thinSplitCoeff (recursiveThinCoeff K q r k)

theorem recursive_thin_rank_le (K : Type) [Field K] (q r k : ℕ) :
    SiteTensor.rank (ofCoeffs (recursiveThinCoeff K q r k)) ≤
      (tensorRank (matrixTensor K q q r))^(k+1) := by
  classical
  let R := tensorRank (matrixTensor K q q r)
  induction k with
  | zero =>
    rw [pow_one]
    obtain ⟨L,M,N,hmat⟩ := rankAtMost_tensorRank (matrixTensor K q q r)
    apply rank_le_of_le
    apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
    refine ⟨fun _ => 1, fun j => Fin.cons (α := fun i =>
      ThinSourceLeg q r (recursiveThinTail q r 0) i → K)
      (L j) (Fin.cons (M j) (Fin.cons (N j) (fun i => nomatch i))), ?_⟩
    funext x
    have he : thinTriangle (x 0) (x 1) (x 2) = matrixTensor K q q r (x 0) (x 1) (x 2) := by
      unfold thinTriangle matrixTensor Tensor.matrixCoefficients
      congr 1
      exact propext (by tauto)
    simp only [recursiveThinCoeff,Lemmata.TensorRank.Tensor.pure,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.cons_zero,Fin.cons_succ,
      one_mul,mul_one,he]
    change _ = ∑ i, L i (x 0) * (M i (x 1) * N i (x 2))
    simpa [Tensor.rankOne,mul_assoc] using congrFun (congrFun (congrFun hmat (x 0)) (x 1)) (x 2)
  | succ k ih =>
    rw [show k+1+1 = (k+1)+1 by rfl,pow_succ]
    exact (thin_split_rank_le (recursiveThinCoeff K q r k)).trans (Nat.mul_le_mul_right _ ih)

#print axioms recursive_thin_rank_le
end
end C5GeneralCycles
