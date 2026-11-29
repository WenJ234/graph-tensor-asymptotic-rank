import C5.EuclideanGapIdentities
import C5.EuclideanCutExpectation

namespace C5Euclidean
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {I G : Type} [Fintype I] [MeasurableSpace G]

def projectionRange [Nonempty I] (a : I → ℝ) : ℝ :=
  (Finset.univ : Finset I).sup' Finset.univ_nonempty a -
    (Finset.univ : Finset I).inf' Finset.univ_nonempty a

theorem integrable_gap_mass (μ : Measure G) (a : I → G → ℝ)
    (ha : ∀ i, Integrable (a i) μ) (A : ProperMask I) :
    Integrable (fun g => scalarGapMass (fun i => a i g) A) μ := by
  let L := (trueSites A.val).inf' A.property.1 a
  let U := (falseSites A.val).sup' A.property.2 a
  have hL : Integrable L μ := by
    refine Finset.inf'_induction A.property.1 _ (p := fun f : G → ℝ => Integrable f μ)
      (fun _ hf _ hg => hf.inf hg) (fun i _ => ha i)
  have hU : Integrable U μ := by
    refine Finset.sup'_induction A.property.2 _ (p := fun f : G → ℝ => Integrable f μ)
      (fun _ hf _ hg => hf.sup hg) (fun i _ => ha i)
  have H := (hL.sub hU).sup (show Integrable (0 : G → ℝ) μ from integrable_zero _ _ _)
  convert H using 1
  funext g
  simp [scalarGapMass,L,U,Finset.inf'_apply,Finset.sup'_apply]

/-- For any integrable projected values, scalar threshold gaps produce
a finite, fixed-index cut law with the expected pair marginals. -/
theorem projected_cut_distribution [Nonempty I] (μ : Measure G)
    (a : I → G → ℝ) (ha : ∀ i, Integrable (a i) μ)
    (hR : 0 < ∫ g, projectionRange (fun i => a i g) ∂μ) :
    ∃ w : ProperMask I → ℝ, (∀ A, 0 ≤ w A) ∧ (∑ A, w A)=1 ∧
      ∀ i j, separation w (fun A => A.val i) (fun A => A.val j) =
        (∫ g, |a i g-a j g| ∂μ)/(∫ g, projectionRange (fun i => a i g) ∂μ) :=
  normalize_cut_expectations μ (fun (A : ProperMask I) i => A.val i)
    (fun A g => scalarGapMass (fun i => a i g) A)
    (fun g => projectionRange (fun i => a i g)) (fun i j g => |a i g-a j g|)
    (integrable_gap_mass μ a ha)
    (fun A g => gap_mass_nonneg (fun i => a i g) A)
    (fun g => scalar_gap_total (fun i => a i g))
    (fun i j g => scalar_gap_pair (fun i => a i g) i j) hR

#print axioms projected_cut_distribution
end
end C5Euclidean
