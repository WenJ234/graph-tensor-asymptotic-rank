import C5.EuclideanGaussianCuts

namespace C5Euclidean
open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace
noncomputable section
variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem placement_dist_le_width (x : I → E) (i j : I) :
    dist (x i) (x j) ≤ meanWidth (placementSites x) (Finset.univ_nonempty.image _) := by
  let A : Finset E := {x i,x j}
  let B := placementSites x
  let hA : A.Nonempty := Finset.insert_nonempty _ _
  let hB : B.Nonempty := Finset.univ_nonempty.image _
  have hAB : A ⊆ B := by
    intro y hy
    have h : y=x i ∨ y=x j := by simpa [A] using hy
    rcases h with rfl | rfl
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h₀ : support A hA ≤ support B hB := by
    intro g
    unfold support
    rw [Finset.sup'_le_iff]
    intro v hv
    exact Finset.le_sup' (fun v => ⟪g,v⟫) (hAB hv)
  have h₁ := integral_mono (integrable_support A hA) (integrable_support B hB) h₀
  have h₂ : meanWidth A hA ≤ meanWidth B hB := by
    unfold meanWidth
    exact mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
  rwa [show meanWidth A hA = dist (x i) (x j) from meanWidth_pair _ _] at h₂

theorem placement_width_pos_of_distinct (x : I → E) {i j : I} (h : x i ≠ x j) :
    0 < meanWidth (placementSites x) (Finset.univ_nonempty.image _) :=
  (dist_pos.mpr h).trans_le (placement_dist_le_width x i j)

#print axioms placement_dist_le_width
#print axioms placement_width_pos_of_distinct
end
end C5Euclidean
