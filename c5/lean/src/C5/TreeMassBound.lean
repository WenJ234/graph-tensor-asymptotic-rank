import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace C5GeneralTrees
noncomputable section

def value (k : ℝ) : ℝ := 2*k + 1/(4*(2*k-1))
def mass (k h : ℝ) : ℝ := (2*h-1)/(4*k-1)

/-- The identity in the centroid proof, valid independently of the tree. -/
theorem mass_identity {k h : ℝ} (hk : 1 ≤ k) :
    4 * value k * mass k h * (1 - mass k h) - 2*h =
      4*(h-1)*(k-h)/(2*k-1) := by
  have h2 : 2*k-1 ≠ 0 := by linarith
  have h4 : 4*k-1 ≠ 0 := by linarith
  unfold mass value
  field_simp
  <;> ring

theorem descendant_mass_bound {k h H : ℝ}
    (hh : 1 ≤ h) (hhH : h ≤ H) (hHk : H ≤ k) :
    2*h ≤ 4 * value k * (h * mass k H / H) * (1 - h * mass k H / H) := by
  have hH : 0 < H := by linarith
  have hk : 1 ≤ k := by linarith
  have h4 : 0 < 4*k-1 := by linarith
  have h2 : 0 < 2*k-1 := by linarith
  have hm : 0 ≤ mass k H := div_nonneg (by linarith) h4.le
  have hv : 0 ≤ 4 * value k := by
    unfold value
    have hpos : 0 ≤ 1/(4*(2*k-1)) := by positivity
    linarith
  let p := h * mass k H / H
  have hp : p ≤ mass k H := (div_le_iff₀ hH).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hhH) hm])
  have hp2 : p ≤ 1/2 := hp.trans ((div_le_iff₀ h4).2 (by linarith))
  have hratio : h/H ≤ 1 := (div_le_iff₀ hH).2 (by simpa using hhH)
  have hp_eq : p - mass k h = (1-h/H)/(4*k-1) := by
    dsimp [p,mass]
    field_simp
    <;> ring
  have hp_ge : mass k h ≤ p := by
    have hp0 : 0 ≤ (1-h/H)/(4*k-1) := div_nonneg (sub_nonneg.mpr hratio) h4.le
    linarith
  have hmul : mass k h * (1-mass k h) ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp_ge) (show 0 ≤ 1-p-mass k h by linarith)]
  have h0 : 0 ≤ 4*(h-1)*(k-h)/(2*k-1) := by
    apply div_nonneg _ h2.le
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h1 := mass_identity (h := h) hk
  have h3 := mul_le_mul_of_nonneg_left hmul hv
  linarith

#print axioms descendant_mass_bound
end
end C5GeneralTrees
