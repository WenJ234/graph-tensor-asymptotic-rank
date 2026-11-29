import C5.ThinFiveCoefficientRank

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.MatrixMultiplication.Foundation
open WheelVerification
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K]
variable {q r n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]

/-- The leg order retains the arbitrary dependent tail. -/
abbrev ThinSourceLeg (q r : ℕ) (B : Fin n → Type) : Fin (n+1) → Type :=
  Fin.cons (Fin r × Fin q) B

abbrev ThinTargetLeg (q r : ℕ) (B : Fin n → Type) : Fin (n+3) → Type :=
  Fin.cons (Fin r × Fin q) (Fin.cons (Fin q × Fin q) (Fin.cons (Fin q × Fin q) B))

instance (i : Fin (n+1)) : Fintype (ThinSourceLeg q r B i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact inferInstanceAs (Fintype (Fin r × Fin q))
  · exact inferInstanceAs (Fintype (B j))

instance (i : Fin (n+3)) : Fintype (ThinTargetLeg q r B i) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => ?_))) i
  · exact inferInstanceAs (Fintype (Fin r × Fin q))
  · exact inferInstanceAs (Fintype (Fin q × Fin q))
  · exact inferInstanceAs (Fintype (Fin q × Fin q))
  · exact inferInstanceAs (Fintype (B j))

def thinSplitCoeff (T : (∀ i, ThinSourceLeg q r B i) → K)
    (u : ∀ i, ThinTargetLeg q r B i) : K :=
  let x : Fin r × Fin q := u 0
  let y : Fin q × Fin q := u 1
  let z : Fin q × Fin q := u 2
  let v (i : Fin n) : B i := u i.succ.succ.succ
  splitAtThin (fun a => T (Fin.cons a v)) x y z

/-- Split one thin/wide leg of an arbitrary tensor, with a multiplicative
cost bounded by the actual rectangular three-leg tensor rank. -/
theorem thin_split_rank_le (T : (∀ i, ThinSourceLeg q r B i) → K) :
    SiteTensor.rank (ofCoeffs (thinSplitCoeff T)) ≤
      SiteTensor.rank (ofCoeffs T) * tensorRank (matrixTensor K q q r) := by
  classical
  let S := SiteTensor.rank (ofCoeffs T)
  let R := tensorRank (matrixTensor K q q r)
  obtain ⟨L,M,N,hmat⟩ := rankAtMost_tensorRank (matrixTensor K q q r)
  have ht (a : Fin r × Fin q) (b : Fin q × Fin q) (c : Fin q × Fin r) :
      thinTriangle a b c = ∑ j : Fin R, L j a * M j b * N j c := by
    have he : thinTriangle a b c = matrixTensor K q q r a b c := by
      unfold thinTriangle matrixTensor Tensor.matrixCoefficients
      congr 1
      exact propext (by tauto)
    rw [he]
    simpa [Tensor.rankOne,mul_assoc] using congrFun (congrFun (congrFun hmat a) b) c
  obtain ⟨w,h,hs⟩ := (GraphTensorVerification.rankLE_iff_restrict_diag T S).mpr (SiteTensor.le_rank _)
  have E : Fin (S*R) ≃ Fin S × Fin R := Fintype.equivOfCardEq (by simp)
  let f (j : Fin S × Fin R) (i : Fin (n+3)) : ThinTargetLeg q r B i → K :=
    Fin.cons (α := fun i => ThinTargetLeg q r B i → K) (L j.2)
      (Fin.cons (M j.2) (Fin.cons (thinSurgeryMap (h j.1 0) (N j.2))
        (fun k => h j.1 k.succ))) i
  apply rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
  refine ⟨fun j => w (E j).1, fun j => f (E j), ?_⟩
  funext u
  let v (i : Fin n) : B i := u i.succ.succ.succ
  let tail (j : Fin S) (_ : Unit) : K := w j * ∏ i : Fin n, h j i.succ (v i)
  let g (a : Fin r × Fin q) : K := T (Fin.cons a v)
  have coeff : g = fun a => ∑ j : Fin S, h j 0 a * tail j () := by
    funext a
    change T (Fin.cons a v) = _
    rw [congrFun hs (Fin.cons a v)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Lemmata.TensorRank.Tensor.pure,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tail]
    change w j * (h j 0 a * (∏ i : Fin n, h j i.succ (v i))) =
      h j 0 a * (w j * (∏ i : Fin n, h j i.succ (v i)))
    ring
  simp only [Lemmata.TensorRank.Tensor.pure]
  unfold thinSplitCoeff
  change splitAtThin g (u 0) (u 1) (u 2) =
    ∑ j : Fin (S*R), w (E j).1 * ∏ i, f (E j) i (u i)
  have H := (congrArg (fun G => splitAtThin G (u 0) (u 1) (u 2)) coeff).trans
    (splitAtThin_product_expansion L M N ht (fun j => h j 0) tail () (u 0) (u 1) (u 2))
  rw [H]
  rw [Equiv.sum_comp E (fun j => w j.1 * ∏ i, f j i (u i))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tail,v]
  change _ = w j.1 * (L j.2 (u 0) * (M j.2 (u 1) *
    (thinSurgeryMap (h j.1 0) (N j.2) (u 2) *
      ∏ i : Fin n, h j.1 i.succ (u i.succ.succ.succ))))
  ring

#print axioms thin_split_rank_le
end
end C5GeneralCycles
