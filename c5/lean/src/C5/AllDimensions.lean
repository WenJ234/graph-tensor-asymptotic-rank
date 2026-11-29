import C5.BinaryExponent
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping

namespace C5Certificate
open OAI OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.ChordGraph
open scoped NNReal
noncomputable section

private def edges : List (Chord 5) :=
 [edge 0 2 (by decide),edge 1 3 (by decide),edge 2 4 (by decide),edge 0 3 (by decide),edge 1 4 (by decide)]

private def qwire (K : Type) [Field K] (q : ℕ) (e : Chord 5) : FiveTensor K :=
  ofRaw ((Raw.diagonal (Fin 2) K (Fin q)).group ![e.val.1,e.val.2])

def cycleAtDimension (K : Type) [Field K] (q : ℕ) : FiveTensor K :=
  (edges.map (qwire K q)).prod

private theorem binary_cycle_eq (K : Type) [Field K] :
    cycleAtDimension K 2 = binaryCycle K := rfl

private theorem qwire_nz {K : Type} [Field K] (q : ℕ) [NeZero q] (e : Chord 5) :
    qwire K q e ≠ 0 := by
  intro h
  have hd : (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
    intro hh
    have hc := congrFun hh (fun _ => (0 : Fin q))
    change (Raw.diagonal (Fin 2) K (Fin q)).coeff (fun _ => (0 : Fin q)) = 0 at hc
    simp [Raw.diagonal,funext_iff] at hc
  exact (((Raw.diagonal (Fin 2) K (Fin q)).group_ne_zero_iff ![e.val.1,e.val.2]).mpr hd)
    ((ofRaw_eq_zero_iff _).mp h)

private theorem qproduct_nz {K : Type} [Field K] (q : ℕ) [NeZero q] (l : List (Chord 5)) :
    (l.map (qwire K q)).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons e l ih => exact mul_ne_zero (qwire_nz q e) ih

private theorem qprice {K : Type} [Field K] (q : ℕ) [NeZero q] (φ : FivePoint K)
    (e : Chord 5) :
    Real.logb 2 (φ.val (qwire K q e) : ℝ) =
    Real.logb 2 (φ.val (qwire K 2 e) : ℝ) * Real.logb 2 q := by
  simpa [qwire,rawLogPrice] using
    (rawLogPrice_group_diagonal (α := Fin q) φ ![e.val.1,e.val.2] 1)

private theorem qproduct_price {K : Type} [Field K] (q : ℕ) [NeZero q] (φ : FivePoint K)
    (l : List (Chord 5)) :
    Real.logb 2 (φ.val (l.map (qwire K q)).prod : ℝ) =
    Real.logb 2 (φ.val (l.map (qwire K 2)).prod : ℝ) * Real.logb 2 q := by
  have logprod (n : ℕ) [NeZero n] (e : Chord 5) (m : List (Chord 5)) :
      Real.logb 2 (φ.val (qwire K n e * (m.map (qwire K n)).prod) : ℝ) =
        Real.logb 2 (φ.val (qwire K n e) : ℝ) +
        Real.logb 2 (φ.val (m.map (qwire K n)).prod : ℝ) := by
    have h1 : 0 < (φ.val (qwire K n e) : ℝ) := by exact_mod_cast spectral_value_pos φ (qwire_nz n e)
    have h2 : 0 < (φ.val (m.map (qwire K n)).prod : ℝ) := by
      exact_mod_cast spectral_value_pos φ (qproduct_nz n m)
    rw [φ.property.2.2.2.1,NNReal.coe_mul,Real.logb_mul h1.ne' h2.ne']
  induction l with
  | nil => simp [φ.property.2.1]
  | cons e l ih =>
      simp only [List.map_cons,List.prod_cons,logprod]
      rw [qprice,ih,add_mul]

theorem exact_five_cycle_at_dimension (K : Type) [Field K] (q : ℕ) (hq : 2 ≤ q) :
    SiteTensor.asymptoticRank (cycleAtDimension K q) = (q : ℝ)^((49:ℝ)/12) := by
  letI : NeZero q := ⟨by omega⟩
  have ht : (1:ℝ) < 2 := by norm_num
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqpos : 0 < (q : ℝ) := zero_lt_one.trans_le hq'
  have hlog : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg ht hq'
  let τ := (49 : ℝ)/12 * Real.logb 2 (q : ℝ)
  have he (φ : FivePoint K) :
      Real.logb 2 (φ.val (cycleAtDimension K q) : ℝ) =
        Real.logb 2 (φ.val (binaryCycle K) : ℝ) * Real.logb 2 q := by
    rw [← binary_cycle_eq K]
    exact qproduct_price q φ edges
  have log_le (n : ℕ) [NeZero n] (φ : FivePoint K) :
      Real.logb 2 (φ.val (cycleAtDimension K n) : ℝ) ≤
        Real.logb 2 (SiteTensor.asymptoticRank (cycleAtDimension K n)) := by
    have h : 0 < (φ.val (cycleAtDimension K n) : ℝ) :=
      by exact_mod_cast spectral_value_pos φ (qproduct_nz n edges)
    exact Real.logb_le_logb_of_le ht h (spectral_value_le_asymptoticRank φ _)
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank (cycleAtDimension K q)
  obtain ⟨ψ,hψ⟩ := exists_spectral_value_eq_asymptoticRank (binaryCycle K)
  have hpos : 0 < SiteTensor.asymptoticRank (cycleAtDimension K q) := by
    rw [← hφ]
    exact_mod_cast spectral_value_pos φ (qproduct_nz q edges)
  have hu := log_le 2 φ
  rw [binary_cycle_eq K, exact_binary_five_cycle_exponent] at hu
  have ha : Real.logb 2 (SiteTensor.asymptoticRank (cycleAtDimension K q)) = τ := by
    apply le_antisymm
    · rw [← hφ,he]
      exact mul_le_mul_of_nonneg_right hu hlog
    · have hl := log_le q ψ
      rw [he,hψ,exact_binary_five_cycle_exponent] at hl
      exact hl
  rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hpos,ha]
  unfold τ
  rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hqpos]

#print axioms exact_five_cycle_at_dimension
end
end C5Certificate
