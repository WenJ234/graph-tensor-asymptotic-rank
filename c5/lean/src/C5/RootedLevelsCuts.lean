import C5.RootedLevelsGraph
import C5.RootedParentCut
import C5.RootedCutTelescoping

namespace C5GeneralTrees.RootedTreeTable
open SimpleGraph
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)

private theorem parentLevel_refl (s : ℝ) (C : T.Level s) :
    T.parentLevel le_rfl C = C := by
  induction C using Quotient.ind with | _ i => rfl

def Descends (child v : T.LevelVertex) : Prop :=
  ∃ h : child.1 ≤ v.1, T.parentLevel (T.levelHeight_strict.monotone h) v.2 = child.2

theorem descends_self (v : T.LevelVertex) : T.Descends v v :=
  ⟨le_rfl,T.parentLevel_refl _ _⟩

theorem descends_parent_iff (r : I) (c v : T.LevelVertex)
    (hv : v ≠ T.zeroVertex r) (hc : v ≠ c) :
    T.Descends c v ↔ T.Descends c (T.vertexParent r v) := by
  have hp : 0 < v.1.val := by
    by_contra! h
    exact hv (T.at_zero_is_root r v (by omega))
  let i : Fin T.levels.card := ⟨v.1.val-1,by have hvlt := v.1.isLt; omega⟩
  have hiv : i ≤ v.1 := by change i.val ≤ v.1.val; dsimp [i]; omega
  have hpar : T.vertexParent r v =
      ⟨i,T.parentLevel (T.levelHeight_strict.monotone hiv) v.2⟩ := by
    simp only [vertexParent,dif_pos hp,i,hiv]
  rw [hpar]
  constructor
  · rintro ⟨hcV,hC⟩
    have hh : c.1.val < v.1.val := by
      by_contra! hd
      have hle : c.1.val ≤ v.1.val := hcV
      have hEq : c.1 = v.1 := Fin.ext (by omega)
      have hv' : v=c := by
        obtain ⟨a,ca⟩ := c
        obtain ⟨b,cb⟩ := v
        dsimp only at hEq
        subst b
        have hbc : cb = ca := (T.parentLevel_refl _ _).symm.trans hC
        exact congrArg (fun z => (⟨a,z⟩ : T.LevelVertex)) hbc
      exact hc hv'
    have hi : c.1 ≤ i := by change c.1.val ≤ i.val; dsimp [i]; omega
    exact ⟨hi,(T.parentLevel_comp (T.levelHeight_strict.monotone hi) (T.levelHeight_strict.monotone hiv) v.2).trans hC⟩
  · rintro ⟨hi,hC⟩
    exact ⟨hi.trans hiv,(T.parentLevel_comp (T.levelHeight_strict.monotone hi) (T.levelHeight_strict.monotone hiv) v.2).symm.trans hC⟩

theorem level_parent_cut (r : I) (c v : T.LevelVertex) (hc : c ≠ T.zeroVertex r) :
    let G := parentGraph (T.zeroVertex r) (T.vertexParent r)
    ¬ (G.deleteEdges {s(c,T.vertexParent r c)}).Reachable (T.zeroVertex r) v ↔
      T.Descends c v := by
  dsimp only
  apply parent_edge_deleted_cut (T.zeroVertex r) (T.vertexParent r) (fun u => u.1.val)
    (T.vertexParent_lower r) c hc (T.Descends c) ?_ (T.descends_self c) (T.descends_parent_iff r c) v
  rintro ⟨h,_⟩
  exact hc (T.at_zero_is_root r c (Nat.eq_zero_of_le_zero h))

#print axioms level_parent_cut
end
end C5GeneralTrees.RootedTreeTable
