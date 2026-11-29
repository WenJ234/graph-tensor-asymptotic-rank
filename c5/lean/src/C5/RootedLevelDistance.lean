import C5.RootedLevelLabels
import C5.RootedParentEdges
import C5.TreeCentroidWeighted

namespace C5GeneralTrees.RootedTreeTable
open SimpleGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)

abbrev levelGraph (r : I) := parentGraph (T.zeroVertex r) (T.vertexParent r)

local instance : DecidableEq T.LevelVertex := Classical.decEq _
local instance (r : I) : Fintype (T.levelGraph r).edgeSet := Fintype.ofFinite _

def levelEdgeIso (r : I) : {v : T.LevelVertex // v ≠ T.zeroVertex r} ≃ (T.levelGraph r).edgeSet :=
  parentEdgeEquiv _ _ (fun v => v.1.val) (T.vertexParent_lower r)

def levelEdgeWeights (r : I) (e : (T.levelGraph r).edgeSet) : ℝ :=
  let c := ((T.levelEdgeIso r).symm e).val
  T.levelHeight c.1 - T.levelHeight (T.vertexParent r c).1

theorem levelEdgeWeights_nonneg (r : I) (e : (T.levelGraph r).edgeSet) :
    0 ≤ T.levelEdgeWeights r e := by
  let c := (T.levelEdgeIso r).symm e
  apply sub_nonneg.mpr
  exact (T.levelHeight_strict (T.vertexParent_lower r c.val c.property)).le

theorem levelParentCut_disagrees (r : I)
    (c : {v : T.LevelVertex // v ≠ T.zeroVertex r}) (a b : I) :
    treeLabelCuts (T.levelGraph r) (T.zeroVertex r) T.labelVertex (T.levelEdgeIso r c) a ≠
      treeLabelCuts (T.levelGraph r) (T.zeroVertex r) T.labelVertex (T.levelEdgeIso r c) b ↔
      T.Descends c.val (T.labelVertex a) ≠ T.Descends c.val (T.labelVertex b) := by
  classical
  have he : (T.levelEdgeIso r c).val = s(c.val,T.vertexParent r c.val) :=
    parentEdgeEquiv_apply_val _ _ _ _ _
  unfold treeLabelCuts
  simp only [ne_eq,decide_eq_decide,he]
  have ha := T.level_parent_cut r c.val (T.labelVertex a) c.property
  have hb := T.level_parent_cut r c.val (T.labelVertex b) c.property
  dsimp only at ha hb
  rw [ha,hb,propext_iff]


theorem path_distance_eq_child_sum (r : I) (a b : I) :
    finiteTreePathDistance (T.levelGraph r) (T.levels_parent_graph_isTree r)
      (T.levelEdgeWeights r) (T.labelVertex a) (T.labelVertex b) =
    ∑ c : {v : T.LevelVertex // v ≠ T.zeroVertex r},
      if T.Descends c.val (T.labelVertex a) = T.Descends c.val (T.labelVertex b)
      then 0 else T.levelHeight c.val.1 - T.levelHeight (T.vertexParent r c.val).1 := by
  classical
  rw [← tree_label_cutDistance_eq (T.levelGraph r) _ (T.zeroVertex r) T.labelVertex]
  unfold treeCutDistance
  symm
  apply Fintype.sum_equiv (T.levelEdgeIso r)
  intro c
  rw [show T.levelEdgeWeights r (T.levelEdgeIso r c) =
      T.levelHeight c.val.1 - T.levelHeight (T.vertexParent r c.val).1 by
    simp only [levelEdgeWeights,Equiv.symm_apply_apply]]
  simp only [T.levelParentCut_disagrees]
  split <;> simp_all

#print axioms path_distance_eq_child_sum
end
end C5GeneralTrees.RootedTreeTable
