import C5.GeneralThinRelabel
import C5.ThinFiveAsymptotic

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.MatrixMultiplication.Foundation
open WheelVerification
open scoped BigOperators
noncomputable section

private theorem closing_power (K : Type) [Field K] (k n : ℕ) :
    (oddThinDyadicCycle K k (Fin.last (2*k+2)))^n =
      ∏ i : Fin (2*k+3), wireDimension K i (finRotate _ i)
        (if i=Fin.last (2*k+2) then 2^n else (2^n)^2) := by
  classical
  unfold oddThinDyadicCycle
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, wireAt_pow_dimension]
  split
  · simp
  · apply congrArg (wireDimension K i (finRotate _ i))
    rw [← pow_mul,Nat.mul_comm]

/-- The rank-root closure for the actual thin cycle at any odd length.
Only the finite-rank construction for arbitrary dimensions remains an input. -/
theorem closing_thin_limit (K : Type) [Field K] (k : ℕ)
    (h : ∀ q r : ℕ,
      SiteTensor.rank (∏ i : Fin (2*k+3), wireDimension K i (finRotate _ i)
        (if i=Fin.last (2*k+2) then r else q)) ≤
        (tensorRank (matrixTensor K q q r))^(k+1)) :
    SiteTensor.asymptoticRank (oddThinDyadicCycle K k (Fin.last (2*k+2))) ≤
      (2:ℝ)^(4*k+4) := by
  have H : SiteTensor.asymptoticRank (oddThinDyadicCycle K k (Fin.last (2*k+2))) ≤
      (SiteTensor.asymptoticRank (triangleWires K 2 1 2))^(k+1) := by
    apply le_of_tendsto_of_tendsto' (tendsto_rank_root _) ((tendsto_rank_root _).pow (k+1))
    intro n
    have hk : SiteTensor.rank ((oddThinDyadicCycle K k (Fin.last (2*k+2)))^n) ≤
        (SiteTensor.rank ((triangleWires K 2 1 2)^n))^(k+1) := by
      rw [closing_power,triangleWires_power,rectWire_rank_eq]
      change _ ≤ (tensorRank (matrixTensor K ((2^n)^2) ((2^n)^2) ((2^n)^1)))^(k+1)
      rw [pow_one]
      exact h ((2^n)^2) (2^n)
    have hh := Nat.cast_le (α:=ℝ).mpr hk
    push_cast at hh
    have h0 : (0:ℝ) ≤ (SiteTensor.rank ((triangleWires K 2 1 2)^n):ℝ) := Nat.cast_nonneg _
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hh (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (Real.rpow_pow_comm h0 ((n:ℝ)⁻¹) (k+1)).symm
  have e : formalOmega K 2 2 1 = 4 := by rw [rectangular_exponent]; norm_num
  rw [triangle_asymptotic_rank_exact,show ((2:ℕ):ℝ)=2 by norm_num,
    show ((1:ℕ):ℝ)=1 by norm_num,e] at H
  norm_num at H
  exact H.trans_eq (by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul]
    congr 1
    )

theorem odd_thin_surgery_bound_of_finite_rank (K : Type) [Field K] (k : ℕ)
    (h : ∀ q r : ℕ,
      SiteTensor.rank (∏ i : Fin (2*k+3), wireDimension K i (finRotate _ i)
        (if i=Fin.last (2*k+2) then r else q)) ≤
        (tensorRank (matrixTensor K q q r))^(k+1)) :
    Real.logb 2 (SiteTensor.asymptoticRank (graphWireTensor K (foldEdges k))) ≤
      ((2*(k:ℝ)+3)*(4*(k:ℝ)+4))/(4*(k:ℝ)+5) := by
  apply odd_thin_dyadic_rotation_upper K k
  intro j
  exact (odd_thin_rotation_rank_le K k j).trans (closing_thin_limit K k h)

#print axioms closing_thin_limit
#print axioms odd_thin_surgery_bound_of_finite_rank
end
end C5GeneralCycles
