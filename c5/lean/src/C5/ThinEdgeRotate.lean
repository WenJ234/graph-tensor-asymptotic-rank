import C5.OddFoldTensor
import WireDimension

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

/-- On each edge of the actual cycle there is one thin wire of dimension 2
and four wide occurrences of dimension 4 across the rotated copies. -/
def thinDyadicCycle (K : Type) [Field K] (thin : Fin 5) : TensorClass (Fin 5) K :=
  ∏ i : Fin 5, wireAt K i (finRotate 5 i) ^ (if i=thin then 1 else 2 : ℕ)

theorem thinDyadicCycle_wires (K : Type) [Field K] (thin : Fin 5) :
    thinDyadicCycle K thin =
      ∏ i : Fin 5, wireDimension K i (finRotate 5 i) (if i=thin then 2 else 4) := by
  unfold thinDyadicCycle
  apply Finset.prod_congr rfl
  intro i _
  rw [wireAt_pow_dimension]
  split <;> norm_num

theorem thinDyadicCycle_rotation_product (K : Type) [Field K] :
    (∏ thin : Fin 5, thinDyadicCycle K thin) =
      (graphWireTensor K (foldEdges 1))^9 := by
  classical
  unfold thinDyadicCycle
  rw [Finset.prod_comm]
  have hr : graphWireTensor K (foldEdges 1) =
      ∏ i : Fin 5, wireAt K i (finRotate 5 i) := by
    unfold graphWireTensor foldEdges
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [hr, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum]
  have h : (∑ e : Fin 5, (if i=e then 1 else 2 : ℕ))=9 := by
    fin_cases i <;> decide
  rw [h]

/-- Exact arithmetic of the C5 rectangular construction, once the local
thin-cycle rank witness has been connected to the asymptotic rank model. -/
theorem c5_rectangular_rotation_upper (K : Type) [Field K]
    (h : ∀ thin : Fin 5, asymptoticRank (thinDyadicCycle K thin) ≤ (2:ℝ)^8) :
    Real.logb 2 (asymptoticRank (graphWireTensor K (foldEdges 1))) ≤ 40/9 := by
  let T := graphWireTensor K (foldEdges 1)
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank T
  have hthin (i : Fin 5) : (φ.val (thinDyadicCycle K i):ℝ) ≤ (2:ℝ)^8 :=
    (spectral_value_le_asymptoticRank φ _).trans (h i)
  have H : (asymptoticRank T)^9 ≤ ((2:ℝ)^8)^5 := by
    calc
      _ = ∏ i : Fin 5, (φ.val (thinDyadicCycle K i):ℝ) := by
        let f := normalizedSpectrum.toRingHom φ
        have hf : (f T : ℝ) = asymptoticRank T := hφ
        rw [← hf, ← NNReal.coe_pow, ← map_pow]
        change (f ((graphWireTensor K (foldEdges 1))^9):ℝ) = _
        rw [← thinDyadicCycle_rotation_product K, map_prod]
        push_cast
        rfl
      _ ≤ ∏ _ : Fin 5, (2:ℝ)^8 :=
        Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) (fun i _ => hthin i)
      _ = _ := by simp
  by_cases h₀ : 0 < asymptoticRank T
  · have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos h₀ 9) H
    rw [Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hl
    change Real.logb 2 (asymptoticRank T) ≤ 40/9
    norm_num at hl
    linarith only [hl]
  · have hz : asymptoticRank T = 0 := le_antisymm (le_of_not_gt h₀)
      (by rw [← hφ]; positivity)
    change Real.logb 2 (asymptoticRank T) ≤ 40/9
    norm_num [hz]

#print axioms thinDyadicCycle_rotation_product
#print axioms c5_rectangular_rotation_upper
end
end C5GeneralCycles
