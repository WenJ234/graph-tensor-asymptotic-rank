import C5.EuclideanProjectiveCuts
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

namespace C5Euclidean
open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def placementSites [DecidableEq E] (x : I → E) : Finset E := Finset.univ.image x

private theorem support_projection_sum [DecidableEq E] (x : I → E) (g : E) :
    projectionRange (fun i => ⟪g,x i⟫) =
      support (placementSites x) (Finset.univ_nonempty.image _) g +
      support (placementSites x) (Finset.univ_nonempty.image _) (-g) := by
  classical
  unfold projectionRange support placementSites
  simp only [Finset.sup'_image, Function.comp_apply, inner_neg_left]
  let L := (Finset.univ : Finset I).inf' Finset.univ_nonempty (fun i => ⟪g,x i⟫)
  obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset I))
    Finset.univ_nonempty (fun i => ⟪g,x i⟫)
  have hM : (Finset.univ : Finset I).sup' Finset.univ_nonempty (fun i => -⟪g,x i⟫) = -L := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j hj
      exact neg_le_neg (Finset.inf'_le _ hj)
    · rw [show L = ⟪g,x i⟫ from h]
      exact Finset.le_sup' (fun j => -⟪g,x j⟫) hi
  rw [hM]
  rfl

private theorem integral_support_neg [DecidableEq E] (x : I → E) :
    let S := placementSites x
    let hS : S.Nonempty := Finset.univ_nonempty.image _
    (∫ u, support S hS (-u) ∂stdGaussian E) = ∫ u, support S hS u ∂stdGaussian E := by
  dsimp only
  let f := support (placementSites x) (Finset.univ_nonempty.image _)
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  have hf := (integrable_support (placementSites x) (Finset.univ_nonempty.image _)).aestronglyMeasurable
  change (∫ u, f (e u) ∂stdGaussian E) = ∫ u, f u ∂stdGaussian E
  rw [← integral_map e.continuous.aemeasurable (show AEStronglyMeasurable f ((stdGaussian E).map e) by rw [he]; exact hf), he]

theorem projection_range_gaussian [DecidableEq E] (x : I → E) :
    Real.sqrt (2*Real.pi) * (∫ g, projectionRange (fun i => ⟪g,x i⟫) ∂stdGaussian E) =
      2 * meanWidth (placementSites x) (Finset.univ_nonempty.image _) := by
  let S := placementSites x
  let hS : S.Nonempty := Finset.univ_nonempty.image _
  let f := support S hS
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hf : Integrable f (stdGaussian E) := integrable_support S hS
  have he := stdGaussian_map e
  have hfn : Integrable (fun g => f (-g)) (stdGaussian E) := by
    change Integrable (f ∘ e) (stdGaussian E)
    exact (show Integrable f ((stdGaussian E).map e) from he.symm ▸ hf).comp_measurable e.continuous.measurable
  simp_rw [support_projection_sum]
  rw [integral_add hf hfn, integral_support_neg]
  unfold meanWidth
  ring

/-- The actual Gaussian threshold-cut law for a nondegenerate finite
Euclidean placement. The weights integrate only scalar interval lengths. -/
theorem gaussian_threshold_cut_law [DecidableEq E] (x : I → E)
    (hW : 0 < meanWidth (placementSites x) (Finset.univ_nonempty.image _)) :
    ∃ w : ProperMask I → ℝ, (∀ A, 0 ≤ w A) ∧ (∑ A, w A)=1 ∧
      ∀ i j, separation w (fun A => A.val i) (fun A => A.val j) =
        dist (x i) (x j)/meanWidth (placementSites x) (Finset.univ_nonempty.image _) := by
  let D := ∫ g, projectionRange (fun i => ⟪g,x i⟫) ∂stdGaussian E
  let c := Real.sqrt (2*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hD' : c*D = 2*meanWidth (placementSites x) (Finset.univ_nonempty.image _) :=
    projection_range_gaussian x
  have hD : 0 < D := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos hc.le hn
    linarith only [H,hD',hW]
  have hproj (i : I) :
      Integrable (fun g : E => ⟪g,x i⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const _
  obtain ⟨w,h0,h1,hw⟩ := projected_cut_distribution (stdGaussian E)
    (fun i g => ⟪g,x i⟫) hproj hD
  refine ⟨w,h0,h1,fun i j => ?_⟩
  rw [hw]
  have hnum : c*(∫ g, |⟪g,x i⟫-⟪g,x j⟫| ∂stdGaussian E) = 2*dist (x i) (x j) := by
    simpa only [c,inner_sub_right, dist_eq_norm] using normalized_integral_abs_inner (x i-x j)
  apply (div_eq_div_iff hD.ne' hW.ne').mpr
  change (∫ g, |⟪g,x i⟫-⟪g,x j⟫| ∂stdGaussian E) *
      meanWidth (placementSites x) (Finset.univ_nonempty.image _) = dist (x i) (x j)*D
  apply (mul_right_inj' hc.ne').mp
  calc
    c * ((∫ g, |⟪g,x i⟫-⟪g,x j⟫| ∂stdGaussian E) *
        meanWidth (placementSites x) (Finset.univ_nonempty.image _)) =
        (c*(∫ g, |⟪g,x i⟫-⟪g,x j⟫| ∂stdGaussian E)) *
          meanWidth (placementSites x) (Finset.univ_nonempty.image _) := by ring
    _ = dist (x i) (x j)*(c*D) := by rw [hnum,hD']; ring
    _ = _ := by ring

#print axioms projection_range_gaussian
#print axioms gaussian_threshold_cut_law
end
end C5Euclidean
