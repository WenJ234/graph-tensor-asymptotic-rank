import C5.ThinFiveActualGraph
import C5.ThinFiveRelabel
import C5.RectangularAlpha
import RectangleNormalization

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

private theorem thin_dyadic_power (K : Type) [Field K] (n : ℕ) :
    (thinDyadicCycle K 4)^n = ∏ i : Fin 5,
      wireDimension K i (finRotate 5 i) (if i=4 then 2^n else (2^n)^2) := by
  classical
  unfold thinDyadicCycle
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, wireAt_pow_dimension]
  split
  · simp
  · rw [← pow_mul,Nat.mul_comm]

private theorem thin_dyadic_rank_power_le (K : Type) [Field K] (n : ℕ) :
    SiteTensor.rank ((thinDyadicCycle K 4)^n) ≤
      (SiteTensor.rank ((triangleWires K 2 1 2)^n))^2 := by
  rw [thin_dyadic_power,triangleWires_power,rectWire_rank_eq]
  change _ ≤ (tensorRank (matrixTensor K ((2^n)^2) ((2^n)^2) ((2^n)^1)))^2
  rw [pow_one]
  exact rank_thin_wires_le_squared_triangle K ((2^n)^2) (2^n)

theorem thin_dyadic_asymptotic_le (K : Type) [Field K] :
    SiteTensor.asymptoticRank (thinDyadicCycle K 4) ≤ (2:ℝ)^8 := by
  have H : SiteTensor.asymptoticRank (thinDyadicCycle K 4) ≤
      (SiteTensor.asymptoticRank (triangleWires K 2 1 2))^2 := by
    apply le_of_tendsto_of_tendsto' (tendsto_rank_root _) ((tendsto_rank_root _).pow 2)
    intro n
    have hk := thin_dyadic_rank_power_le K n
    have h := Nat.cast_le (α:=ℝ).mpr hk
    push_cast at h
    have h0 : (0:ℝ) ≤ (SiteTensor.rank ((triangleWires K 2 1 2)^n) : ℝ) := Nat.cast_nonneg _
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (Real.rpow_pow_comm h0 ((n:ℝ)⁻¹) 2).symm
  have e : formalOmega K 2 2 1 = 4 := by
    rw [rectangular_exponent]
    norm_num
  rw [triangle_asymptotic_rank_exact,show ((2:ℕ):ℝ)=2 by norm_num,
    show ((1:ℕ):ℝ)=1 by norm_num,e] at H
  norm_num at H ⊢
  exact H

/-- Auxiliary C5 construction in §6.3, from actual rectangular
decompositions and all five rotated copies, rather than the stronger
49/12 result used as a shortcut. -/
theorem actual_c5_rectangular_surgery_upper (K : Type) [Field K] :
    Real.logb 2 (SiteTensor.asymptoticRank (graphWireTensor K (foldEdges 1))) ≤ 40/9 :=
  c5_rectangular_rotation_upper K (fun i =>
    (thin_rotation_rank_le K i).trans (thin_dyadic_asymptotic_le K))

#print axioms thin_dyadic_asymptotic_le
#print axioms actual_c5_rectangular_surgery_upper
end
end C5GeneralCycles
