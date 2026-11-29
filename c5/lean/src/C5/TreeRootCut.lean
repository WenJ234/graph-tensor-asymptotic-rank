import C5.TreePathCuts

namespace C5GeneralTrees
open SimpleGraph

variable {V : Type*}

/-- Adding a single edge can link only the two components of its endpoints.
Induction along an actual walk gives the two sides of a deleted tree edge. -/
private theorem walk_from_one_side (G : SimpleGraph V) (a b x y : V)
    (p : G.Walk x y)
    (hx : (G.deleteEdges {s(a,b)}).Reachable a x ∨
      (G.deleteEdges {s(a,b)}).Reachable b x) :
    (G.deleteEdges {s(a,b)}).Reachable a y ∨
      (G.deleteEdges {s(a,b)}).Reachable b y := by
  induction p with
  | nil => exact hx
  | @cons u v w huv t ih =>
    apply ih
    by_cases he : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hr : (G.deleteEdges {s(a,b)}).Reachable u v :=
        (deleteEdges_adj.mpr ⟨huv, by simpa using he⟩).reachable
      exact hx.imp (·.trans hr) (·.trans hr)

theorem tree_deleted_edge_root_iff (G : SimpleGraph V) (hG : G.IsTree)
    {a b : V} (hab : G.Adj a b) (root u v : V) :
    let H := G.deleteEdges {s(a,b)}
    H.Reachable u v ↔ (H.Reachable root u ↔ H.Reachable root v) := by
  dsimp only
  let H := G.deleteEdges {s(a,b)}
  have hh : ¬ H.Reachable a b := isBridge_iff.mp
    ((isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) hab)
  have sides (x : V) : H.Reachable a x ∨ H.Reachable b x := by
    obtain ⟨p⟩ := hG.connected.preconnected a x
    exact walk_from_one_side G a b a x p (Or.inl .rfl)
  constructor
  · intro h
    exact ⟨(·.trans h), (·.trans h.symm)⟩
  · intro he
    rcases sides root with hr | hr
    · rcases sides u with hu | hu
      · exact (hr.symm.trans hu).symm.trans (he.mp (hr.symm.trans hu))
      · have hn : ¬ H.Reachable root u := fun h => hh (hr.trans (h.trans hu.symm))
        rcases sides v with hv | hv
        · exact (hn (he.mpr (hr.symm.trans hv))).elim
        · exact hu.symm.trans hv
    · rcases sides u with hu | hu
      · have hn : ¬ H.Reachable root u := fun h => hh (hu.trans (h.symm.trans hr.symm))
        rcases sides v with hv | hv
        · exact hu.symm.trans hv
        · exact (hn (he.mpr (hr.symm.trans hv))).elim
      · exact (hr.symm.trans hu).symm.trans (he.mp (hr.symm.trans hu))

private theorem walk_far_from_root (G : SimpleGraph V) (a b root x y : V)
    (p : (G.deleteEdges {s(a,b)}).Walk x y)
    (hx : ¬ (G.deleteEdges {s(a,b)}).Reachable root x) :
    (G.deleteIncidenceSet root).Reachable x y := by
  induction p with
  | nil => exact .rfl
  | @cons u v w huv t ih =>
    have hv : ¬ (G.deleteEdges {s(a,b)}).Reachable root v :=
      fun h => hx (h.trans huv.reachable.symm)
    have hru : u ≠ root := by rintro rfl; exact hx .rfl
    have hrv : v ≠ root := by rintro rfl; exact hv .rfl
    exact (deleteIncidenceSet_adj.mpr ⟨(deleteEdges_adj.mp huv).1,hru,hrv⟩).reachable.trans (ih hv)

/-- The far side of a root-oriented edge lies in a single component
of the tree with the root isolated. -/
theorem tree_edge_far_side_same_component (G : SimpleGraph V) (hG : G.IsTree)
    {a b : V} (hab : G.Adj a b) (root u v : V)
    (hu : ¬ (G.deleteEdges {s(a,b)}).Reachable root u)
    (hv : ¬ (G.deleteEdges {s(a,b)}).Reachable root v) :
    (G.deleteIncidenceSet root).connectedComponentMk u =
      (G.deleteIncidenceSet root).connectedComponentMk v := by
  obtain ⟨p⟩ := (tree_deleted_edge_root_iff G hG hab root u v).mpr
    ⟨fun h => (hu h).elim,fun h => (hv h).elim⟩
  exact ConnectedComponent.sound (walk_far_from_root G a b root u v p hu)

#print axioms tree_deleted_edge_root_iff
#print axioms tree_edge_far_side_same_component
end C5GeneralTrees
