import C5.EuclideanGaussianCuts

namespace C5Euclidean
open OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

def placedWidth (x : Fin 5 → E) : ℝ := meanWidth (placementSites x) (Finset.univ_nonempty.image _)

theorem gaussian_five_cycle_ceiling (x : Fin 5 → E) (hW : 0 < placedWidth x) :
    dist (x 0) (x 1)/placedWidth x + dist (x 1) (x 2)/placedWidth x +
      dist (x 2) (x 3)/placedWidth x + dist (x 3) (x 4)/placedWidth x +
      dist (x 4) (x 0)/placedWidth x ≤ 4 := by
  obtain ⟨w,hn,h1,h⟩ := gaussian_threshold_cut_law x hW
  unfold placedWidth
  rw [← h 0 1, ← h 1 2, ← h 2 3, ← h 3 4, ← h 4 0]
  exact five_cut_average w hn h1 _ _ _ _ _

theorem gaussian_split_path_ceiling (x : Fin 5 → E) (hW : 0 < placedWidth x) :
    dist (x 2) (x 3)/placedWidth x + dist (x 3) (x 4)/placedWidth x +
      dist (x 4) (x 0)/placedWidth x ≤ 2 + dist (x 2) (x 0)/placedWidth x := by
  obtain ⟨w,hn,h1,h⟩ := gaussian_threshold_cut_law x hW
  unfold placedWidth
  rw [← h 2 3, ← h 3 4, ← h 4 0, ← h 2 0]
  exact path_cut_average w hn h1 _ _ _ _

private theorem separation_le_one {A : Type} [Fintype A] (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (u v : A → Bool) :
    separation w u v ≤ 1 := by
  rw [← h1]
  apply Finset.sum_le_sum
  intro a _
  have h : cross (u a) (v a) ≤ 1 := by
    unfold cross
    split <;> norm_num
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw a)

theorem gaussian_fixed_split_test {A : Type} [Fintype A] (x : Fin 5 → E)
    (hW : 0 < placedWidth x) (n : ℝ) (r : A → ℝ) (hn : 1 ≤ n)
    (hr : ∀ i, 0 < r i ∧ r i ≤ n) (hcut : n^3 ≤ ∑ i, r i) :
    n^(dist (x 2) (x 3)/placedWidth x + dist (x 3) (x 4)/placedWidth x +
      dist (x 4) (x 0)/placedWidth x) ≤
      ∑ i, (r i)^(dist (x 2) (x 0)/placedWidth x) := by
  obtain ⟨w,h0,h1,hw⟩ := gaussian_threshold_cut_law x hW
  have hSep : dist (x 2) (x 0)/placedWidth x ≤ 1 := by
    unfold placedWidth
    rw [← hw 2 0]
    exact separation_le_one w h0 h1 _ _
  exact fixed_split_scalar n _ _ r hn hSep (gaussian_split_path_ceiling x hW) hr hcut

#print axioms gaussian_five_cycle_ceiling
#print axioms gaussian_split_path_ceiling
#print axioms gaussian_fixed_split_test
end
end C5Euclidean
