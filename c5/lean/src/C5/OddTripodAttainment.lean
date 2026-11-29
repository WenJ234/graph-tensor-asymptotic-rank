import C5.OddFoldTensor
import C5.TripodSpectrum

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification C5GeneralTrees
open scoped BigOperators
noncomputable section

private theorem eval_wire_pos (K : Type) [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (a b : Fin 3) : 0 < (φ.val (wireAt K a b) : ℝ) := by
  have h : (Raw.diagonal (Fin 2) K (Fin 2)).coeff ≠ 0 := by
    intro he
    have hz := congrFun he (fun _=> (0:Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _=> (0:Fin 2)) = 0 at hz
    simp [Raw.diagonal,funext_iff] at hz
  have hn : wireAt K a b ≠ 0 := by
    intro hz
    exact (((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff ![a,b]).mpr h)
      ((ofRaw_eq_zero_iff _).mp hz)
  exact_mod_cast spectral_value_pos φ hn

/-- A genuine normalized spectral point with tripod distances attains the
odd-cycle lower value; the tripod is built from a maximizing rectangular point. -/
theorem odd_tripod_attains (K : Type) [Field K] (k : ℕ) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin (2*k+3)) K → _ → Prop),
    ∃ w : Fin 3 → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ i j, rawWireDistance φ 1 i j =
        treeCutDistance (fun e i => decide (e=foldColor k i)) w i j) ∧
      (∑ i, rawWireDistance φ 1 i (finRotate _ i)) =
          (2*k+2:ℝ)+1/(4*(2*k+1)) := by
  let T := triangleWires K (2*k+1) 1 1
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank T
  let ψ := groupSpectralPoint (foldColor k) (fold_color_surjective k) φ
  obtain ⟨w,hw,hw'⟩ := grouped_spectrum_tripod (foldColor k) (fold_color_surjective k) φ
  refine ⟨ψ,w,hw,hw',?_⟩
  change (∑ i, rawWireDistance (groupSpectralPoint _ (fold_color_surjective k) φ) 1 i
    (finRotate _ i)) = _
  simp_rw [grouped_wire_distance]
  rw [fold_color_wire_sum k (rawWireDistance φ 1) (rawWireDistance_symm φ 1)]
  have h : (φ.val T : ℝ) = (2:ℝ)^formalOmega K (2*k+1:ℕ) 1 1 := by
    rw [hφ,triangle_asymptotic_rank_exact,Nat.cast_one]
  have he := congrArg (Real.logb 2) h
  rw [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at he
  let a := (φ.val (wireAt K (0:Fin 3) 1) : ℝ)
  let b := (φ.val (wireAt K (2:Fin 3) 0) : ℝ)
  let c := (φ.val (wireAt K (2:Fin 3) 1) : ℝ)
  have ha : 0 < a := eval_wire_pos K φ 0 1
  have hb : 0 < b := eval_wire_pos K φ 2 0
  have hc : 0 < c := eval_wire_pos K φ 2 1
  have ev : (φ.val T : ℝ) = a^(2*k+1)*b*c := by
    change ((normalizedSpectrum.toRingHom φ) T : ℝ) = _
    simp [T,triangleWires,map_mul,map_pow,NNReal.coe_mul,NNReal.coe_pow,a,b,c,mul_assoc]
    rfl
  rw [ev,Real.logb_mul (mul_ne_zero (pow_ne_zero _ ha.ne') hb.ne') hc.ne',
    Real.logb_mul (pow_ne_zero _ ha.ne') hb.ne', Real.logb_pow,
    odd_cycle_rectangle_value K _ (by push_cast; nlinarith [show (0:ℝ) ≤ (k:ℝ) by positivity])] at he
  rw [rawWireDistance_symm φ 1 1 2]
  change (2*k+1:ℕ)*(1*Real.logb 2 a) + 1*Real.logb 2 c + 1*Real.logb 2 b = _
  push_cast at he ⊢
  linarith

#print axioms odd_tripod_attains
end
end C5GeneralCycles
