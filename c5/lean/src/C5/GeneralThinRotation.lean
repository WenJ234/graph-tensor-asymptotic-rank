import C5.OddFoldTensor
import WireDimension

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

/-- The odd-cycle thin pattern with one dimension-2 edge and all other edges
of dimension 4. -/
def oddThinDyadicCycle (K : Type) [Field K] (k : ℕ) (thin : Fin (2*k+3)) :
    TensorClass (Fin (2*k+3)) K :=
  ∏ i : Fin (2*k+3), wireAt K i (finRotate (2*k+3) i) ^
    (if i=thin then 1 else 2 : ℕ)

theorem odd_thin_dyadic_rotation_product (K : Type) [Field K] (k : ℕ) :
    (∏ thin : Fin (2*k+3), oddThinDyadicCycle K k thin) =
      (graphWireTensor K (foldEdges k))^(4*k+5) := by
  classical
  unfold oddThinDyadicCycle
  rw [Finset.prod_comm]
  have hr : graphWireTensor K (foldEdges k) =
      ∏ i : Fin (2*k+3), wireAt K i (finRotate (2*k+3) i) := by
    unfold graphWireTensor foldEdges
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [hr, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have eh (j : Fin (2*k+3)) : (if i=j then 1 else 2 : ℕ) =
      (if j=i then 1 else 0) + 2 * (if j=i then 0 else 1) := by
    by_cases h : j=i
    · subst j; simp
    · simp [h, Ne.symm h]
  simp_rw [eh,Finset.sum_add_distrib,← Finset.mul_sum]
  have hcount : ∑ j : Fin (2*k+3), (if j=i then 0 else 1 : ℕ) = 2*k+2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [if_pos rfl, add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun j hj => by
      simp [(Finset.mem_erase.mp hj).1])]
    simp
  rw [hcount]
  simp
  omega

/-- Multiplying the local thin-cycle witnesses gives the general §6.3
dyadic endpoint arithmetic at α = 1/2. This lemma does not assume or
supply a local rank construction at arbitrary odd length. -/
theorem odd_thin_dyadic_rotation_upper (K : Type) [Field K] (k : ℕ)
    (h : ∀ i : Fin (2*k+3), asymptoticRank (oddThinDyadicCycle K k i) ≤ (2:ℝ)^(4*k+4)) :
    Real.logb 2 (asymptoticRank (graphWireTensor K (foldEdges k))) ≤
      ((2*(k:ℝ)+3)*(4*(k:ℝ)+4))/(4*(k:ℝ)+5) := by
  let T := graphWireTensor K (foldEdges k)
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank T
  have hthin (i : Fin (2*k+3)) : (φ.val (oddThinDyadicCycle K k i):ℝ) ≤ (2:ℝ)^(4*k+4) :=
    (spectral_value_le_asymptoticRank φ _).trans (h i)
  have H : (asymptoticRank T)^(4*k+5) ≤ ((2:ℝ)^(4*k+4))^(2*k+3) := by
    calc
      _ = ∏ i : Fin (2*k+3), (φ.val (oddThinDyadicCycle K k i):ℝ) := by
        let f := normalizedSpectrum.toRingHom φ
        have hf : (f T : ℝ) = asymptoticRank T := hφ
        rw [← hf, ← NNReal.coe_pow, ← map_pow]
        change (f ((graphWireTensor K (foldEdges k))^(4*k+5)):ℝ) = _
        rw [← odd_thin_dyadic_rotation_product K, map_prod]
        push_cast
        rfl
      _ ≤ ∏ _ : Fin (2*k+3), (2:ℝ)^(4*k+4) :=
        Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) (fun i _ => hthin i)
      _ = _ := by simp
  change Real.logb 2 (asymptoticRank T) ≤ _
  by_cases hpos : 0 < asymptoticRank T
  · have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos hpos (4*k+5)) H
    rw [Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hl
    push_cast at hl
    apply (le_div_iff₀ (by positivity : 0 < 4*(k:ℝ)+5)).2
    simpa [mul_assoc,mul_comm,mul_left_comm] using hl
  · have hz : asymptoticRank T = 0 := le_antisymm (le_of_not_gt hpos)
      (by rw [← hφ]; positivity)
    rw [hz]
    simp
    positivity

#print axioms odd_thin_dyadic_rotation_product
#print axioms odd_thin_dyadic_rotation_upper
end
end C5GeneralCycles
