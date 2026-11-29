import C5.EuclideanCutAverages
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Field

namespace C5Euclidean
open MeasureTheory
open scoped BigOperators

/-- If finite scalar cut masses at each direction are nonnegative,
integrable, and have the stated pointwise range and pair identities,
their expectations normalized by the expected range give the same
pair marginals. This requires no joint direction-threshold measure. -/
theorem normalize_cut_expectations
    {G A I : Type} [MeasurableSpace G] [Fintype A]
    (μ : Measure G) (cut : A → I → Bool) (mass : A → G → ℝ)
    (diameter : G → ℝ) (difference : I → I → G → ℝ)
    (hm : ∀ A, Integrable (mass A) μ)
    (hpos : ∀ A g, 0 ≤ mass A g)
    (hTotal : ∀ g, (∑ A, mass A g) = diameter g)
    (hPair : ∀ i j g, separation (fun A => mass A g) (fun A => cut A i) (fun A => cut A j) =
      difference i j g)
    (hRange : 0 < ∫ g, diameter g ∂μ) :
    ∃ w : A → ℝ, (∀ A, 0 ≤ w A) ∧ (∑ A, w A)=1 ∧
      ∀ i j, separation w (fun A => cut A i) (fun A => cut A j) =
        (∫ g, difference i j g ∂μ)/(∫ g, diameter g ∂μ) := by
  let D : ℝ := ∫ g, diameter g ∂μ
  let w : A → ℝ := fun A => (∫ g, mass A g ∂μ)/D
  have hD : 0 < D := hRange
  refine ⟨w,fun A => div_nonneg (integral_nonneg (hpos A)) hD.le,?_,?_⟩
  · unfold w
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun A _ => hm A)]
    simp_rw [hTotal]
    exact div_self hD.ne'
  · intro i j
    have hh (A : A) : Integrable (fun g => mass A g * cross (cut A i) (cut A j)) μ :=
      (hm A).mul_const _
    have hEq : (∫ g, difference i j g ∂μ) =
        ∑ A, (∫ g, mass A g ∂μ) * cross (cut A i) (cut A j) := by
      simp_rw [← hPair i j]
      unfold separation
      rw [integral_finsetSum _ (fun A _ => hh A)]
      simp only [integral_mul_const]
    rw [hEq,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro A _
    dsimp [w]
    ring

#print axioms normalize_cut_expectations
end C5Euclidean
