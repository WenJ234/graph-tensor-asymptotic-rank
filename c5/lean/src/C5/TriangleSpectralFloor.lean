import C5.RectangularAlpha
import RectangleNormalization

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped NNReal
noncomputable section

abbrev TrianglePoint (K : Type) [Field K] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)

private theorem wire_eval_pos (K : Type) [Field K] (φ : TrianglePoint K)
    (a b : Fin 3) : 0 < (φ.val (wireAt K a b) : ℝ) := by
  have h : (Raw.diagonal (Fin 2) K (Fin 2)).coeff ≠ 0 := by
    intro he
    have hz := congrFun he (fun _ => (0:Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ => (0:Fin 2)) = 0 at hz
    simp [Raw.diagonal,funext_iff] at hz
  have hw : wireAt K a b ≠ 0 := by
    intro hz
    exact (((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff ![a,b]).mpr h)
      ((ofRaw_eq_zero_iff _).mp hz)
  exact_mod_cast spectral_value_pos φ hw

private theorem triangle_log_eval (K : Type) [Field K] (φ : TrianglePoint K)
    (a b c : ℕ) :
    Real.logb 2 (φ.val (triangleWires K a b c) : ℝ) =
      (a:ℝ)*rawWireDistance φ 1 0 1 + (b:ℝ)*rawWireDistance φ 1 2 0 +
        (c:ℝ)*rawWireDistance φ 1 2 1 := by
  let f := normalizedSpectrum.toRingHom φ
  let x := (φ.val (wireAt K (0:Fin 3) 1) : ℝ)
  let y := (φ.val (wireAt K (2:Fin 3) 0) : ℝ)
  let z := (φ.val (wireAt K (2:Fin 3) 1) : ℝ)
  have hx : 0 < x := wire_eval_pos K φ 0 1
  have hy : 0 < y := wire_eval_pos K φ 2 0
  have hz : 0 < z := wire_eval_pos K φ 2 1
  have ev : (f (triangleWires K a b c) : ℝ) = x^a * (y^b*z^c) := by
    simp only [triangleWires,map_mul,map_pow,NNReal.coe_mul,NNReal.coe_pow]
    rfl
  change Real.logb 2 (f (triangleWires K a b c) : ℝ) =
    ↑a*(1*Real.logb 2 x) + ↑b*(1*Real.logb 2 y) + ↑c*(1*Real.logb 2 z)
  rw [ev,Real.logb_mul (pow_pos hx a).ne' (mul_pos (pow_pos hy b) (pow_pos hz c)).ne',
    Real.logb_mul (pow_pos hy b).ne' (pow_pos hz c).ne']
  simp only [Real.logb_pow,one_mul]
  ring

private theorem triangle_linear_le (K : Type) [Field K] (φ : TrianglePoint K)
    (a b c : ℕ) :
    (a:ℝ)*rawWireDistance φ 1 0 1 + (b:ℝ)*rawWireDistance φ 1 2 0 +
        (c:ℝ)*rawWireDistance φ 1 2 1 ≤ formalOmega K a c b := by
  rw [← triangle_log_eval]
  have h := spectral_value_le_asymptoticRank φ (triangleWires K a b c)
  rw [triangle_asymptotic_rank_exact] at h
  have xpos : 0 < (φ.val (triangleWires K a b c) : ℝ) := by
    let f := normalizedSpectrum.toRingHom φ
    change 0 < (f (triangleWires K a b c):ℝ)
    simp only [triangleWires,map_mul,map_pow,NNReal.coe_mul,NNReal.coe_pow]
    exact mul_pos (pow_pos (wire_eval_pos K φ 0 1) _) (mul_pos
      (pow_pos (wire_eval_pos K φ 2 0) _) (pow_pos (wire_eval_pos K φ 2 1) _))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) xpos h
  rwa [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at hlog

/-- A maximizing square spectral point assigns every distinct pair at least
two thirds. The three perturbations have exact rectangular exponent 25/3. -/
theorem square_spectral_point_floor (K : Type) [Field K] :
    ∃ φ : TrianglePoint K, ∀ i j : Fin 3, i ≠ j →
      (2:ℝ)/3 ≤ rawWireDistance φ 1 i j := by
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank (triangleWires K 1 1 1)
  refine ⟨φ,?_⟩
  have he := triangle_log_eval K φ 1 1 1
  rw [hφ,triangle_asymptotic_rank_exact] at he
  norm_num only [Nat.cast_one] at he
  rw [square_exponent,Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at he
  have H1 := triangle_linear_le K φ 3 4 4
  have H2 := triangle_linear_le K φ 4 3 4
  have H3 := triangle_linear_le K φ 4 4 3
  norm_num only [Nat.cast_ofNat] at H1 H2 H3
  rw [show formalOmega K 3 4 4 = 25/3 by rw [rectangular_exponent]; norm_num] at H1
  rw [show formalOmega K 4 4 3 = 25/3 by rw [rectangular_exponent]; norm_num] at H2
  rw [show formalOmega K 4 3 4 = 25/3 by rw [rectangular_exponent]; norm_num] at H3
  have h01 : (2:ℝ)/3 ≤ rawWireDistance φ 1 0 1 := by linarith only [he,H1]
  have h20 : (2:ℝ)/3 ≤ rawWireDistance φ 1 2 0 := by linarith only [he,H2]
  have h21 : (2:ℝ)/3 ≤ rawWireDistance φ 1 2 1 := by linarith only [he,H3]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h01 | exact h20 | exact h21 |
    (rw [rawWireDistance_symm]; first | exact h01 | exact h20 | exact h21)

#print axioms square_spectral_point_floor
end
end C5GeneralCycles
