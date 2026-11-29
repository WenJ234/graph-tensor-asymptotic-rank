import C5.RootedLevelAggregate
import C5.FiniteHeightDistance

namespace C5GeneralTrees
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem all_level_sum {m : ℕ} (hm : 0 < m) (H : Fin m → ℝ)
    (hH : StrictMono H) (a b s : Fin m) :
    (∑ i : Fin m, (H i - H ⟨i.val-1,by have hp := i.isLt; omega⟩) *
      ((if H i ≤ H a then 1 else 0) + (if H i ≤ H b then 1 else 0) -
      2*(if H i ≤ H s then 1 else 0))) = H a + H b - 2*H s := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ]
    have hz : (H 0 - H ⟨(0:ℕ)-1,by omega⟩) = 0 := sub_self _
    simp only [Fin.val_zero,hz,zero_mul,zero_add]
    convert finite_weighted_level_distance H hH a b s using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (⟨i.succ.val-1,by have hp := i.succ.isLt; omega⟩ : Fin (n+1)) = i.castSucc := by
      apply Fin.ext
      change i.val+1-1 = i.val
      omega
    simp only [heightGap,hi]

namespace RootedTreeTable
open SimpleGraph
variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)
local instance levelVertexDecEq : DecidableEq T.LevelVertex := Classical.decEq _
local instance levelEdgesFintype (r : I) : Fintype (T.levelGraph r).edgeSet := Fintype.ofFinite _

/-- The actual weighted graph built from the rooted product levels
realizes exactly the distances between labels, repetitions allowed. -/
theorem path_distance_recovers_table (r a b : I) :
    finiteTreePathDistance (T.levelGraph r) (T.levels_parent_graph_isTree r)
      (T.levelEdgeWeights r) (T.labelVertex a) (T.labelVertex b) =
    T.height a + T.height b - 2*T.meet a b := by
  rw [T.path_distance_eq_level_sum]
  let ia := T.levelIndex (T.height a) (T.mem_level_height a)
  let ib := T.levelIndex (T.height b) (T.mem_level_height b)
  let is := T.levelIndex (T.meet a b) (T.mem_level_meet a b)
  have e₁ : T.levelHeight ia = T.height a := T.height_levelIndex _ _
  have e₂ : T.levelHeight ib = T.height b := T.height_levelIndex _ _
  have e₃ : T.levelHeight is = T.meet a b := T.height_levelIndex _ _
  simpa only [levelIncrement,e₁,e₂,e₃] using
    all_level_sum T.levels_pos T.levelHeight T.levelHeight_strict ia ib is

#print axioms path_distance_recovers_table
end RootedTreeTable

open OAI.HyperbolicObstruction.PlanarRecursion

/-- The centroid bound applies to the metric itself, not to a supplied
abstract cut decomposition. Only the defining metric/four-point laws
and the normalized spectral copositive inequality are hypotheses. -/
theorem four_point_cycle_upper {I : Type*} [Fintype I] [Nonempty I]
    (d : I → I → ℝ) (r : I) (next : I ≃ I) (k : ℕ)
    (hk : 1 ≤ k) (hm : Fintype.card I = 2*k+1)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (ht : ∀ i j l, d i l ≤ d i j+d j l)
    (hf : ∀ i j l, d r j + d i l ≤ max (d r i+d j l) (d r l+d i j))
    (hcopo : ∀ prob : I → ℝ, (∀ i, 0 ≤ prob i) → (∑ i,prob i)=1 →
      2*(∑ i,∑ j,prob i*prob j*d i j) ≤ 1) :
    (∑ i, d i (next i)) ≤ value k := by
  let T := RootedTreeTable.ofFourPoint d r hn hs hz ht hf
  letI : DecidableEq T.LevelVertex := RootedTreeTable.levelVertexDecEq T
  letI : Fintype (T.levelGraph r).edgeSet := RootedTreeTable.levelEdgesFintype T r
  have hD (i j : I) :
      finiteTreePathDistance (T.levelGraph r) (T.levels_parent_graph_isTree r)
        (T.levelEdgeWeights r) (T.labelVertex i) (T.labelVertex j) = d i j := by
    change finiteTreePathDistance (T.levelGraph r) (T.levels_parent_graph_isTree r)
      (T.levelEdgeWeights r) (T.labelVertex i) (T.labelVertex j) = d i j
    have he : T.height i + T.height j - 2*T.meet i j = d i j := by
      change d r i+d r j-2*((d r i+d r j-d i j)/2) = d i j
      ring
    exact (T.path_distance_recovers_table r i j).trans he
  have H := finite_tree_cycle_upper (T.levelGraph r) (T.levels_parent_graph_isTree r) T.labelVertex
    (T.levelEdgeWeights r) next k hk hm (T.levelEdgeWeights_nonneg r) (by
      intro prob hp hsum
      simpa only [hD] using hcopo prob hp hsum)
  simpa only [hD] using H

#print axioms four_point_cycle_upper
end
end C5GeneralTrees
