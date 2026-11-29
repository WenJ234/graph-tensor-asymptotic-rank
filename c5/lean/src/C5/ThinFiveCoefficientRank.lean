import C5.ThinEdgeSurgery
import TriangleRankBridge

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.MatrixMultiplication.Foundation
open WheelVerification
open scoped BigOperators
noncomputable section

abbrev ThinFiveLeg (q r : ℕ) : Fin 5 → Type :=
  ![Fin r × Fin q, Fin q × Fin q, Fin q × Fin q, Fin q × Fin q, Fin q × Fin r]

instance (q r : ℕ) (i : Fin 5) : Fintype (ThinFiveLeg q r i) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))))) i
  all_goals exact inferInstanceAs (Fintype (_ × _))

def thinFiveCoeff (K : Type) [Field K] (q r : ℕ) (x : ∀ i, ThinFiveLeg q r i) : K := by
  let A : Fin r × Fin q := x 0
  let B : Fin q × Fin q := x 1
  let C : Fin q × Fin q := x 2
  let D : Fin q × Fin q := x 3
  let E : Fin q × Fin r := x 4
  exact if A.2=B.1 ∧ B.2=C.1 ∧ C.2=D.1 ∧ D.2=E.1 ∧ E.2=A.1 then 1 else 0

private theorem thin_triangle_matrix (K : Type) [Field K] (q r : ℕ)
    (a : Fin r × Fin q) (b : Fin q × Fin q) (c : Fin q × Fin r) :
    thinTriangle a b c = matrixTensor K q q r a b c := by
  unfold thinTriangle matrixTensor Tensor.matrixCoefficients
  congr 1
  exact propext (by tauto)

/-- The actual five-site coefficient tensor with a thin closing edge has
rank at most the square of that rectangular triangle's rank. -/
theorem thin_five_coefficient_rank (K : Type) [Field K] (q r : ℕ) :
    SiteTensor.rank (ofCoeffs (thinFiveCoeff K q r)) ≤ (tensorRank (matrixTensor K q q r))^2 := by
  classical
  let R := tensorRank (matrixTensor K q q r)
  obtain ⟨L,M,N,hmat⟩ := rankAtMost_tensorRank (matrixTensor K q q r)
  have h₃ (a : Fin r × Fin q) (b : Fin q × Fin q) (c : Fin q × Fin r) :
      thinTriangle a b c = ∑ i : Fin R, L i a*M i b*N i c := by
    rw [thin_triangle_matrix K q r a b c]
    change _ = _
    simpa [Tensor.rankOne, mul_assoc] using congrFun (congrFun (congrFun hmat a) b) c
  have E : Fin (R^2) ≃ Fin R × Fin R := Fintype.equivOfCardEq (by simp [pow_two])
  let f (j : Fin R × Fin R) (i : Fin 5) : ThinFiveLeg q r i → K :=
    Fin.cons (α := fun i => ThinFiveLeg q r i → K) (L j.2) (Fin.cons (M j.2) (Fin.cons (thinSurgeryMap (L j.1) (N j.2))
      (Fin.cons (M j.1) (Fin.cons (N j.1) (fun i => Fin.elim0 i))))) i
  apply rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
  refine ⟨fun _ => 1, fun s => f (E s), ?_⟩
  funext x
  change thinFiveCoeff K q r x = ∑ s : Fin (R^2), 1 * ∏ i, f (E s) i (x i)
  simp only [one_mul,Equiv.sum_comp E (fun t => ∏ i, f t i (x i))]
  rw [show thinFiveCoeff K q r x =
      splitAtThin (fun a => thinTriangle a (x 3) (x 4)) (x 0) (x 1) (x 2) by
    dsimp [thinFiveCoeff,splitAtThin,thinTriangle]
    split <;> split <;> simp_all [and_assoc, and_left_comm, eq_comm] <;> tauto]
  let tail (j : Fin R) (_ : Unit) := M j (x 3)*N j (x 4)
  have ht : (fun a => thinTriangle a (x 3) (x 4)) =
      fun a => ∑ j : Fin R, L j a*tail j () := by
    funext a
    simpa only [tail,mul_assoc] using h₃ a (x 3) (x 4)
  rw [ht,splitAtThin_product_expansion L M N h₃ L tail () (x 0) (x 1) (x 2)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [f,tail,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.cons_zero,Fin.cons_succ]
  change _ = L s.2 (x 0) * (M s.2 (x 1) * (thinSurgeryMap (L s.1) (N s.2) (x 2) * (M s.1 (x 3) * (N s.1 (x 4) * 1))))
  ring

#print axioms thin_five_coefficient_rank
end
end C5GeneralCycles
