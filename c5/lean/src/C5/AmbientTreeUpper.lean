import C5.TreeSpectralMaximum
import Mathlib.Topology.MetricSpace.GromovProduct

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators

/-- Interface for the segment geometry of an ambient real tree.
Here path o x t parametrizes the root segment by distance from o.
Two root segments agree at depth t exactly up to their tripod meet,
whose depth is the Gromov product. Repeated endpoints are allowed. -/
structure RootSegmentTree (X : Type*) [MetricSpace X] where
  path : X → X → ℝ → X
  at_dist : ∀ o x s t, 0 ≤ s → s ≤ dist o x → 0 ≤ t → t ≤ dist o x →
    dist (path o x s) (path o x t) = |s-t|
  source : ∀ o x, path o x 0 = o
  target : ∀ o x, path o x (dist o x) = x
  meet_iff : ∀ o x y t, 0 ≤ t → t ≤ dist o x → t ≤ dist o y →
    (path o x t = path o y t ↔ t ≤ Metric.gromovProduct o x y)

namespace RootSegmentTree

theorem prefix_min_le_meet {X : Type*} [MetricSpace X]
    (T : RootSegmentTree X) (o x y z : X) :
    min (Metric.gromovProduct o x z) (Metric.gromovProduct o z y) ≤
      Metric.gromovProduct o x y := by
  let t := min (Metric.gromovProduct o x z) (Metric.gromovProduct o z y)
  have ht : 0 ≤ t := le_min (Metric.gromovProduct_nonneg ..) (Metric.gromovProduct_nonneg ..)
  have h₁ : t ≤ Metric.gromovProduct o x z := min_le_left _ _
  have h₂ : t ≤ Metric.gromovProduct o z y := min_le_right _ _
  have hx := h₁.trans (Metric.gromovProduct_le_dist_left o x z)
  have hy := h₂.trans (Metric.gromovProduct_le_dist_right o z y)
  have hz := h₁.trans (Metric.gromovProduct_le_dist_right o x z)
  have hxz := (T.meet_iff o x z t ht hx hz).mpr h₁
  have hzy := (T.meet_iff o z y t ht hz hy).mpr h₂
  exact (T.meet_iff o x y t ht hx hy).mp (hxz.trans hzy)

theorem four_point {X : Type*} [MetricSpace X] (T : RootSegmentTree X)
    (r i j l : X) :
    dist r j + dist i l ≤ max (dist r i + dist j l) (dist r l + dist i j) := by
  have H := T.prefix_min_le_meet r i l j
  simp only [Metric.gromovProduct_eq] at H
  rcases le_total ((dist r i+dist r j-dist i j)/2)
      ((dist r j+dist r l-dist j l)/2) with h|h
  · rw [min_eq_left h] at H
    exact le_max_of_le_right (by linarith only [H])
  · rw [min_eq_right h] at H
    exact le_max_of_le_left (by linarith only [H])

end RootSegmentTree

/-- Upper direction of Theorem 5.1 from an ambient real-tree root
segment realization, with no finite marking injectivity assumption. -/
theorem ambient_tree_spectral_upper (K : Type) [Field K] (k : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin (2*k+3)) K → _ → Prop))
    {X : Type*} [MetricSpace X] (T : RootSegmentTree X) (f : Fin (2*k+3) → X)
    (hf : ∀ i j, rawWireDistance φ 1 i j = dist (f i) (f j)) :
    (∑ i, rawWireDistance φ 1 i (finRotate _ i)) ≤ (2*k+2:ℝ)+1/(4*(2*k+1)) := by
  apply (odd_four_point_spectral_maximum K k).2
  refine ⟨φ,?_,rfl⟩
  intro r i j l
  simp_rw [hf]
  exact T.four_point (f r) (f i) (f j) (f l)

#print axioms RootSegmentTree.four_point
#print axioms ambient_tree_spectral_upper
end C5GeneralCycles
