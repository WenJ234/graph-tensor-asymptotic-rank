import C5.RootedTreeLevels
import C5.RootedParentTree

namespace C5GeneralTrees.RootedTreeTable
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)

def levels : Finset ℝ := by
  classical
  exact insert 0 (Finset.univ.image (fun p : I × I => T.meet p.1 p.2))

theorem levels_pos : 0 < T.levels.card := by
  classical
  exact Finset.card_pos.mpr ⟨0,by simp [levels]⟩

def levelHeight (i : Fin T.levels.card) : ℝ := T.levels.orderEmbOfFin rfl i

theorem levelHeight_strict : StrictMono T.levelHeight :=
  (T.levels.orderEmbOfFin rfl).strictMono

theorem levelHeight_zero :
    T.levelHeight ⟨0,T.levels_pos⟩ = 0 := by
  classical
  unfold levelHeight
  rw [Finset.orderEmbOfFin_zero rfl T.levels_pos]
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [levels])
  · have hm := Finset.min'_mem T.levels (Finset.card_pos.mp T.levels_pos)
    change T.levels.min' _ ∈ insert 0 (Finset.univ.image _) at hm
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
    · rcases Finset.mem_image.mp h with ⟨p,_,hp⟩
      rw [← hp]
      exact T.meet_nonneg _ _

abbrev LevelVertex : Type _ := Σ i : Fin T.levels.card, T.Level (T.levelHeight i)

instance : Fintype T.LevelVertex := by
  classical
  change Fintype (Σ i : Fin T.levels.card, T.Level (T.levelHeight i))
  let _ (i : Fin T.levels.card) : Fintype (T.Level (T.levelHeight i)) := Fintype.ofFinite _
  infer_instance

def zeroVertex (r : I) : T.LevelVertex :=
  ⟨⟨0,T.levels_pos⟩,T.atLevel _ r (by rw [T.levelHeight_zero]; exact T.height_nonneg _)⟩

theorem at_zero_is_root (r : I) (v : T.LevelVertex) (hv : v.1.val=0) :
    v = T.zeroVertex r := by
  obtain ⟨i,c⟩ := v
  have he : i = (⟨0,T.levels_pos⟩ : Fin T.levels.card) := Fin.ext hv
  subst i
  unfold zeroVertex
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  have hs : Subsingleton (T.Level (T.levelHeight ⟨0,T.levels_pos⟩)) := by
    rw [T.levelHeight_zero]
    exact T.levelZero_subsingleton
  exact hs.allEq _ _

def vertexParent (r : I) (v : T.LevelVertex) : T.LevelVertex :=
  if hv : 0 < v.1.val then
    let i : Fin T.levels.card := ⟨v.1.val-1,by have hvlt := v.1.isLt; omega⟩
    ⟨i,T.parentLevel (T.levelHeight_strict.monotone (by change i.val ≤ v.1.val; dsimp [i]; omega)) v.2⟩
  else T.zeroVertex r

theorem vertexParent_lower (r : I) (v : T.LevelVertex) (hv : v ≠ T.zeroVertex r) :
    (T.vertexParent r v).1.val < v.1.val := by
  have hp : 0 < v.1.val := by
    by_contra! h
    exact hv (T.at_zero_is_root r v (by omega))
  unfold vertexParent
  rw [dif_pos hp]
  change v.1.val - 1 < v.1.val
  omega

theorem levels_parent_graph_isTree (r : I) :
    (parentGraph (T.zeroVertex r) (T.vertexParent r)).IsTree :=
  parentGraph_isTree (T.zeroVertex r) (T.vertexParent r) (fun v => v.1.val) (T.vertexParent_lower r)

#print axioms levels_parent_graph_isTree
end
end C5GeneralTrees.RootedTreeTable
