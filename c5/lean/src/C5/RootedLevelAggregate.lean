import C5.RootedLevelDistance

namespace C5GeneralTrees.RootedTreeTable
open scoped BigOperators
open SimpleGraph
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)

local instance : DecidableEq T.LevelVertex := Classical.decEq _
local instance (r : I) : Fintype (T.levelGraph r).edgeSet := Fintype.ofFinite _
local instance (s : ℝ) : Fintype (T.Level s) := Fintype.ofFinite _

def levelIncrement (i : Fin T.levels.card) : ℝ :=
  T.levelHeight i - T.levelHeight ⟨i.val-1,by have h := i.isLt; omega⟩

theorem levelIncrement_zero : T.levelIncrement ⟨0,T.levels_pos⟩ = 0 := by
  unfold levelIncrement
  exact sub_self _

private theorem parent_gap_eq (r : I) (v : T.LevelVertex) (hv : v ≠ T.zeroVertex r) :
    T.levelHeight v.1 - T.levelHeight (T.vertexParent r v).1 = T.levelIncrement v.1 := by
  have hp : 0 < v.1.val := by
    by_contra! h
    exact hv (T.at_zero_is_root r v (by omega))
  unfold vertexParent
  rw [dif_pos hp]
  rfl

/-- Aggregate the child-indexed graph cut sum by its actual levels. -/
theorem path_distance_eq_level_sum (r a b : I) :
    finiteTreePathDistance (T.levelGraph r) (T.levels_parent_graph_isTree r)
      (T.levelEdgeWeights r) (T.labelVertex a) (T.labelVertex b) =
    ∑ i : Fin T.levels.card, T.levelIncrement i *
      ((if T.levelHeight i ≤ T.height a then 1 else 0) +
       (if T.levelHeight i ≤ T.height b then 1 else 0) -
       2*(if T.levelHeight i ≤ T.meet a b then 1 else 0)) := by
  classical
  let f (v : T.LevelVertex) : ℝ := T.levelIncrement v.1 *
    (if T.Descends v (T.labelVertex a) = T.Descends v (T.labelVertex b) then 0 else 1)
  rw [T.path_distance_eq_child_sum]
  calc
    _ = ∑ c : {v : T.LevelVertex // v ≠ T.zeroVertex r}, f c.val := by
      apply Finset.sum_congr rfl
      intro c _
      rw [T.parent_gap_eq r c.val c.property]
      dsimp only [f]
      split <;> simp_all
    _ = ∑ v : T.LevelVertex, f v := by
      have hzero : f (T.zeroVertex r) = 0 := by
        change T.levelIncrement ⟨0,T.levels_pos⟩ * _ = 0
        rw [T.levelIncrement_zero,zero_mul]
      have H : (∑ v : {v : T.LevelVertex // ¬ v ≠ T.zeroVertex r}, f v.val) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        rw [not_ne_iff.mp v.property,hzero]
      simpa only [H,add_zero] using (Fintype.sum_subtype_add_sum_subtype
        (fun v : T.LevelVertex => v ≠ T.zeroVertex r) f)
    _ = _ := by
      change (∑ v : Σ i : Fin T.levels.card, T.Level (T.levelHeight i), f v) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, ← Finset.mul_sum]
      rw [T.level_separator_count]

#print axioms path_distance_eq_level_sum
end
end C5GeneralTrees.RootedTreeTable
