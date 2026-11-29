import C5.ThinFiveCoefficientRank
import C5.HeterogeneousCycleWires

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification C5CycleSurgery
open scoped BigOperators
noncomputable section

abbrev thinFiveAlphabet (q r : ℕ) (i : Fin 5) : Type :=
  Fin (if i = 4 then r else q)

instance (q r : ℕ) (i : Fin 5) : Fintype (thinFiveAlphabet q r i) := by
  infer_instance

private def thinFivePortEquiv (q r : ℕ) (i : Fin 5) :
    ThinFiveLeg q r i ≃ HeteroPort (thinFiveAlphabet q r) (finRotate 5) i := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))))) i
  all_goals exact Equiv.refl _

/-- The thin five-cycle coefficient model is the actual product of wires,
with dimensions q,q,q,q,r in cyclic order. -/
theorem thin_five_coeff_eq_actual_wires (K : Type) [Field K] (q r : ℕ) :
    ofCoeffs (thinFiveCoeff K q r) =
      ∏ i : Fin 5, wireDimension K i (finRotate 5 i) (if i=4 then r else q) := by
  have he : ofCoeffs (thinFiveCoeff K q r) =
      ofCoeffs (heteroEntries (thinFiveAlphabet q r) K (finRotate 5)) := by
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (thinFivePortEquiv q r)
    intro x
    change thinFiveCoeff K q r x =
      heteroEntries (thinFiveAlphabet q r) K (finRotate 5) (fun i => thinFivePortEquiv q r i (x i))
    unfold thinFiveCoeff heteroEntries
    dsimp only
    congr 1
    apply propext
    rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_one]
    change ((x 0).2=(x 1).1 ∧ (x 1).2=(x 2).1 ∧ (x 2).2=(x 3).1 ∧
      (x 3).2=(x 4).1 ∧ (x 4).2=(x 0).1) ↔
      ((x 0).2=(x 1).1 ∧ (x 1).2=(x 2).1 ∧ (x 2).2=(x 3).1 ∧
      (x 3).2=(x 4).1 ∧ (x 4).2=(x 0).1)
    rfl
  rw [he,hetero_entries_eq_wires]
  apply Finset.prod_congr rfl
  intro i _
  rfl

theorem rank_thin_wires_le_squared_triangle (K : Type) [Field K] (q r : ℕ) :
    SiteTensor.rank (∏ i : Fin 5, wireDimension K i (finRotate 5 i) (if i=4 then r else q)) ≤
      (tensorRank (matrixTensor K q q r))^2 := by
  rw [← thin_five_coeff_eq_actual_wires]
  exact thin_five_coefficient_rank K q r

#print axioms rank_thin_wires_le_squared_triangle
end
end C5GeneralCycles
