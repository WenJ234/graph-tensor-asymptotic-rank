import C5.CyclePowerCoordinates
import C5.RectangularRankLower
import C5RankBridge

namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
noncomputable section

theorem concrete_binary_c5_rank_lower (F : Type) [Field F] :
    (2 : ℝ)^((49 : ℝ)/12) ≤ SiteTensor.asymptoticRank (concreteCycle (Fin 2) F) := by
  unfold SiteTensor.asymptoticRank
  apply le_ciInf
  intro k
  rw [concrete_cycle_fin_power]
  let n : ℕ := 2^(k+1)
  have hn : 2 ≤ n := by
    dsimp [n]
    exact le_self_pow (by omega) (by omega)
  have hl := C5Certificate.rectangular_rank_lower F hn
  have hr : tensorRank (matrixTensor F (n^3) n n) ≤ rank (concreteCycle (Fin n) F) :=
    rectangular_rank_le_cycle F n
  have hv : (n : ℝ)^((49 : ℝ)/12) ≤ (rank (concreteCycle (Fin n) F) : ℝ) :=
    hl.trans (Nat.cast_le.mpr hr)
  have npos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have rankpos : 0 < (rank (concreteCycle (Fin n) F) : ℝ) :=
    (Real.rpow_pos_of_pos npos _).trans_le hv
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) rankpos.le
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using hv

#print axioms concrete_binary_c5_rank_lower
end
end C5CycleRegrouping
