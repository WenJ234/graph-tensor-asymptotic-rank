import C5.CycleSpliceTensor
import WireDimension
import WireGraphStructure

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

def spliceCycle (K : Type) [Field K] (q n : ℕ) : TensorClass.{0} (Fin (n+1)) K :=
  ∏ i : Fin (n+1), wireDimension K i (finRotate _ i) q

private theorem splice_cycle_is_closed (K : Type) [Field K] (q n : ℕ) :
    spliceCycle K q n = ofCoeffs (closedPathTensorCoeff K q n) := by
  rw [closed_path_eq_wire_cycle]
  rfl

theorem wire_cycle_splice_rank (K : Type) [Field K] (q s t : ℕ) :
    rank (spliceCycle K q (t+s)) ≤ rank (spliceCycle K q s)*rank (spliceCycle K q t) := by
  simp only [splice_cycle_is_closed]
  exact closed_path_compose_rank K q s t

private theorem splice_cycle_pow (K : Type) [Field K] (q n N : ℕ) :
    (spliceCycle K q n)^N = spliceCycle K (q^N) n := by
  unfold spliceCycle
  rw [← Finset.prod_pow]
  simp_rw [wireDimension_pow]

theorem wire_cycle_splice_asymptotic_rank (K : Type) [Field K] (q s t : ℕ) :
    asymptoticRank (spliceCycle K q (t+s)) ≤
      asymptoticRank (spliceCycle K q s)*asymptoticRank (spliceCycle K q t) := by
  apply le_of_tendsto_of_tendsto' (tendsto_rank_root _)
    ((tendsto_rank_root _).mul (tendsto_rank_root _))
  intro n
  have hn := wire_cycle_splice_rank K (q^n) s t
  have he : rank ((spliceCycle K q (t+s))^n) ≤
      rank ((spliceCycle K q s)^n)*rank ((spliceCycle K q t)^n) := by
    simpa only [splice_cycle_pow] using hn
  have h0 := Real.rpow_le_rpow (Nat.cast_nonneg (rank ((spliceCycle K q (t+s))^n)))
    (Nat.cast_le (α := ℝ).mpr he) (inv_nonneg.mpr (Nat.cast_nonneg n))
  push_cast at h0
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h0
  exact h0

private theorem binary_splice_pos (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    0 < asymptoticRank (spliceCycle K 2 n) := by
  have H : spliceCycle K 2 n ≠ 0 := by
    let es := List.ofFn (fun i : Fin (n+1) => (i,finRotate (n+1) i))
    have e : spliceCycle K 2 n = WenJ.GraphTensor.MaxCut.graphClass (K := K) es := by
      unfold spliceCycle WenJ.GraphTensor.MaxCut.graphClass
      simp only [es,List.map_ofFn,List.prod_ofFn]
      rfl
    rw [e]
    exact WenJ.GraphTensor.MaxCut.graphClass_ne_zero es
  haveI : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank (spliceCycle K 2 n)
  rw [← hφ]
  exact_mod_cast spectral_value_pos φ H

/-- The §6.3 cycle-composition bound, with n=s+1 and ℓ=t+1,
and target length n+ℓ-1. -/
theorem wire_cycle_splice_exponent (K : Type) [Field K] (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Real.logb 2 (asymptoticRank (spliceCycle K 2 (t+s))) ≤
      Real.logb 2 (asymptoticRank (spliceCycle K 2 s)) +
      Real.logb 2 (asymptoticRank (spliceCycle K 2 t)) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (binary_splice_pos K (t+s) (by omega))
    (wire_cycle_splice_asymptotic_rank K 2 s t)
  rwa [Real.logb_mul (binary_splice_pos K s hs).ne' (binary_splice_pos K t ht).ne'] at h

#print axioms wire_cycle_splice_exponent
end
end C5GeneralCycles
