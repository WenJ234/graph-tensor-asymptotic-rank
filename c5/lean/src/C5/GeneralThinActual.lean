import C5.GeneralThinPortValuesMatch
import C5.GeneralThinLimit

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.MatrixMultiplication.Foundation
open WheelVerification C5CycleSurgery
open scoped BigOperators
noncomputable section

/-- The recursively split tensor is the original tensor product of wires,
with the final wire of width r and all others of width q. -/
theorem recursive_thin_eq_actual_wires (K : Type) [Field K] (q r k : ℕ) :
    ofCoeffs (recursiveThinCoeff K q r k) =
      ∏ i : Fin (2*k+3), wireDimension K i (finRotate _ i)
        (if i=Fin.last (2*k+2) then r else q) := by
  let W : Fin (2*k+3) → ℕ := thinCycleWidth q r
  let L (i : Fin (2*k+3)) := Fin (W i)
  have h : ofCoeffs (recursiveThinCoeff K q r k) =
      ofCoeffs (heteroEntries L K (finRotate (2*k+3))) := by
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (thinPortEquiv q r k)
    intro u
    let x (i : Fin (2*k+3)) := thinPortEquiv q r k i (u i)
    change recursiveThinCoeff K q r k u = heteroEntries L K (finRotate (2*k+3)) x
    rw [recursive_thin_natural_checks, hetero_cycle_coeff_natural]
    have E (j : ℕ) (hj : j < 2*k+3) : recursivePortValues u j = actualPortValues W x j := by
      have H := point_ports_match q r k u ⟨j,hj⟩
      change recursivePortValues u j = finPortValues (x ⟨j,hj⟩) at H
      unfold actualPortValues
      rw [dif_pos hj]
      exact H
    have H := portChecks_congr (2*k+3) (by omega) E
    by_cases h' : cyclicPortChecks (2*k+3) (recursivePortValues u)
    · rw [if_pos h',if_pos (H.mp h')]
    · rw [if_neg h',if_neg (fun e => h' (H.mpr e))]
  rw [h,hetero_entries_eq_wires]
  apply Finset.prod_congr rfl
  intro i _
  rfl

theorem actual_thin_rank_le (K : Type) [Field K] (q r k : ℕ) :
    SiteTensor.rank (∏ i : Fin (2*k+3), wireDimension K i (finRotate _ i)
      (if i=Fin.last (2*k+2) then r else q)) ≤
      (tensorRank (matrixTensor K q q r))^(k+1) := by
  rw [← recursive_thin_eq_actual_wires]
  exact recursive_thin_rank_le K q r k

theorem odd_thin_dyadic_surgery_upper (K : Type) [Field K] (k : ℕ) :
    Real.logb 2 (SiteTensor.asymptoticRank (graphWireTensor K (foldEdges k))) ≤
      ((2*(k:ℝ)+3)*(4*(k:ℝ)+4))/(4*(k:ℝ)+5) :=
  odd_thin_surgery_bound_of_finite_rank K k (fun q r => actual_thin_rank_le K q r k)

#print axioms actual_thin_rank_le
#print axioms odd_thin_dyadic_surgery_upper
end
end C5GeneralCycles
