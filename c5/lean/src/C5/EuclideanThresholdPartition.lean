import C5.EuclideanThresholdMask
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace C5Euclidean
open MeasureTheory
open scoped BigOperators ENNReal
variable {I : Type} [Fintype I]
noncomputable section

def IsProperMask (A : I → Bool) : Prop := (trueSites A).Nonempty ∧ (falseSites A).Nonempty
abbrev ProperMask (I : Type) [Fintype I] := {A : I → Bool // IsProperMask A}
instance : Fintype (ProperMask I) := by
  classical
  exact Fintype.ofFinite _

def thresholdRange (a : I → ℝ) (A : ProperMask I) : Set ℝ :=
  Set.Ico ((falseSites A.val).sup' A.property.2 a) ((trueSites A.val).inf' A.property.1 a)

theorem threshold_mem_range (a : I → ℝ) (A : ProperMask I) (t : ℝ) :
    t ∈ thresholdRange a A ↔ thresholdMask a t = A.val :=
  (threshold_mask_interval a A.val t A.property.1 A.property.2).symm

/-- Integrating the pointwise finite partition identity in the threshold
coordinate, at a fixed direction. No product measure is used. -/
theorem threshold_mass_partition (a : I → ℝ) (s : Finset (ProperMask I)) (J : Set ℝ)
    (hJ : MeasurableSet J)
    (h : ∀ t, t ∈ J ↔ ∃ A ∈ s, thresholdMask a t = A.val) :
    (∑ A ∈ s, volume (thresholdRange a A)) = volume J := by
  classical
  have E (t : ℝ) :
      (∑ A ∈ s, (thresholdRange a A).indicator (1 : ℝ → ℝ≥0∞) t) =
        J.indicator (1 : ℝ → ℝ≥0∞) t := by
    by_cases ht : t ∈ J
    · obtain ⟨A,hA,hAt⟩ := (h t).mp ht
      rw [Finset.sum_eq_single_of_mem A hA]
      · rw [Set.indicator_of_mem ((threshold_mem_range a A t).mpr hAt), Set.indicator_of_mem ht]
      · intro B hB hBA
        apply Set.indicator_of_notMem
        intro hb
        apply hBA
        exact Subtype.ext (((threshold_mem_range a B t).mp hb).symm.trans hAt)
    · rw [Set.indicator_of_notMem ht]
      apply Finset.sum_eq_zero
      intro A hA
      apply Set.indicator_of_notMem
      intro hAt
      exact ht ((h t).mpr ⟨A,hA,(threshold_mem_range a A t).mp hAt⟩)
  calc
    _ = ∫⁻ t, ∑ A ∈ s, (thresholdRange a A).indicator (1 : ℝ → ℝ≥0∞) t := by
      have hM : ∀ A ∈ s, Measurable ((thresholdRange a A).indicator (1 : ℝ → ℝ≥0∞)) :=
        fun A _ => measurable_const.indicator (show MeasurableSet (thresholdRange a A) from measurableSet_Ico)
      rw [lintegral_finsetSum s hM]
      apply Finset.sum_congr rfl
      intro A _
      exact (lintegral_indicator_one (show MeasurableSet (thresholdRange a A) from measurableSet_Ico)).symm
    _ = volume J := by simp_rw [E, lintegral_indicator_one hJ]

def scalarGapMass (a : I → ℝ) (A : ProperMask I) : ℝ :=
  max ((trueSites A.val).inf' A.property.1 a - (falseSites A.val).sup' A.property.2 a) 0

theorem threshold_scalar_partition (a : I → ℝ) (s : Finset (ProperMask I)) (u v : ℝ)
    (h : ∀ t, t ∈ Set.Ico u v ↔ ∃ A ∈ s, thresholdMask a t = A.val) :
    (∑ A ∈ s, scalarGapMass a A) = max (v-u) 0 := by
  have E := threshold_mass_partition a s (Set.Ico u v) measurableSet_Ico h
  have H (A : ProperMask I) : volume (thresholdRange a A) ≠ ⊤ := by
    rw [thresholdRange,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have E' := congrArg ENNReal.toReal E
  rw [ENNReal.toReal_sum (fun A _ => H A), Real.volume_Ico, ENNReal.toReal_ofReal'] at E'
  simpa only [thresholdRange, Real.volume_Ico, ENNReal.toReal_ofReal', scalarGapMass] using E'

#print axioms threshold_mass_partition
#print axioms threshold_scalar_partition
end
end C5Euclidean
