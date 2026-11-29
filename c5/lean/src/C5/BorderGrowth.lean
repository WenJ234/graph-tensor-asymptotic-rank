import C5.BinaryExponent
import RankPowerModels
import BorderPowerSpan
import Lemmata.TensorRank.Proof.Growth

/-! Ordinary and affine-Zariski border-rank root limits in Theorem 1.1. -/
namespace C5CycleRegrouping
open Filter
open scoped Topology
open Lemmata.TensorRank Lemmata.TensorRank.Tensor
open OddCliquePaper

noncomputable section

private theorem affineBorderExists {F I : Type*} [Field F] [Fintype I] {V : I → Type*}
    [∀ i, Fintype (V i)] (T : Tensor F I V) :
    ∃ r : ℕ, InAffineZariskiClosure {X | rank X ≤ r} T :=
  ⟨rank T, fun f hf => hf T (show T ∈ {X | rank X ≤ rank T} from by change rank T ≤ rank T; exact le_rfl)⟩

def affineBorderRank {F I : Type*} [Field F] [Fintype I] {V : I → Type*}
    [∀ i, Fintype (V i)] (T : Tensor F I V) : ℕ := by
  classical
  exact Nat.find (affineBorderExists T)

theorem affineBorderRank_mem_closure {F I : Type*} [Field F] [Fintype I] {V : I → Type*}
    [∀ i, Fintype (V i)] (T : Tensor F I V) :
    InAffineZariskiClosure {X | rank X ≤ affineBorderRank T} T := by
  classical
  exact Nat.find_spec (affineBorderExists T)

theorem affineBorderRank_le_rank {F I : Type*} [Field F] [Fintype I] {V : I → Type*}
    [∀ i, Fintype (V i)] (T : Tensor F I V) : affineBorderRank T ≤ rank T := by
  classical
  exact Nat.find_min' (affineBorderExists T)
    (fun f hf => hf T (show T ∈ {X | rank X ≤ rank T} from by change rank T ≤ rank T; exact le_rfl))

theorem asymptoticRank_le_affineBorderRank {F I : Type*} [Field F] [Fintype I]
    [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)] (T : Tensor F I V) :
    asymptoticRank T ≤ (affineBorderRank T : ℝ) := by
  classical
  let r := affineBorderRank T
  have h : InAffineZariskiClosure {X | rank X ≤ r} T := Nat.find_spec (affineBorderExists T)
  apply asymptoticRank_le_of_polynomial_power_bound T 1 (r : ℝ) (by norm_num)
    (Nat.cast_nonneg _) (Fintype.card (∀ i, V i))
  intro n hn
  have hb := rank_power_le_of_zariski n r T h
  exact_mod_cast (by simpa only [one_mul] using hb :
    rank (power T n) ≤ 1 * (n+1)^Fintype.card (∀ i, V i) * r^n)

theorem tendsto_border_rank_root {F I : Type*} [Field F] [Fintype I]
    [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)] (T : Tensor F I V) :
    Tendsto (fun n : ℕ => (affineBorderRank (power T n) : ℝ)^((n : ℝ)⁻¹))
      atTop (𝓝 (asymptoticRank T)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_power_rank_root T)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := asymptoticRank_le_affineBorderRank (power T n)
    rw [asymptoticRank_power] at h
    have hm := Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg _) _) h
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    simpa only [Real.pow_rpow_inv_natCast (asymptoticRank_nonneg T) (Nat.ne_of_gt hn)] using hm
  · exact Eventually.of_forall fun n => Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (affineBorderRank_le_rank _)) (inv_nonneg.mpr (Nat.cast_nonneg n))

def c5BinaryCoeff (F : Type) [Field F] : Tensor F (Fin 5) (fun _ => Bool → Fin 2) :=
  consistentCoeff

set_option maxHeartbeats 1000000 in
theorem c5_binary_rank_root_exact (F : Type) [Field F] :
    asymptoticRank (c5BinaryCoeff F) = (2 : ℝ)^((49 : ℝ)/12) := by
  rw [← GraphTensorVerification.asymptotic_rank_agreement]
  change OAI.LinearAlgebra.SpectralBooks.SiteTensor.asymptoticRank (concreteCycle (Fin 2) F) = _
  rw [← asymptoticRank_fiveChordTensor]
  change OAI.LinearAlgebra.SpectralBooks.SiteTensor.asymptoticRank (C5Certificate.binaryCycle F) = _
  have hu := C5Certificate.exact_binary_five_cycle_exponent F
  have hp : 0 < OAI.LinearAlgebra.SpectralBooks.SiteTensor.asymptoticRank
      (C5Certificate.binaryCycle F) := by
    change 0 < OAI.LinearAlgebra.SpectralBooks.SiteTensor.asymptoticRank (fiveChordTensor F)
    rw [asymptoticRank_fiveChordTensor]
    exact (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le (concrete_binary_c5_rank_lower F)
  rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hp,hu]

theorem c5_binary_ordinary_and_border_growth (F : Type) [Field F] :
    Tendsto (fun n : ℕ => (rank (power (c5BinaryCoeff F) n) : ℝ)^((n : ℝ)⁻¹))
      atTop (𝓝 ((2 : ℝ)^((49 : ℝ)/12))) ∧
    Tendsto (fun n : ℕ => (affineBorderRank (power (c5BinaryCoeff F) n) : ℝ)^((n : ℝ)⁻¹))
      atTop (𝓝 ((2 : ℝ)^((49 : ℝ)/12))) := by
  rw [← c5_binary_rank_root_exact F]
  exact ⟨tendsto_power_rank_root _, tendsto_border_rank_root _⟩

#print axioms c5_binary_ordinary_and_border_growth
end
end C5CycleRegrouping
