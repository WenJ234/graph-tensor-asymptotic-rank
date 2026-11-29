import C5.TreeCycleCut
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace C5GeneralTrees
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- A unique simple path uses an edge precisely when deleting it separates
its endpoints. This also covers a path whose endpoints coincide. -/
theorem tree_path_uses_edge_iff (G : SimpleGraph V)
    (hG : G.IsTree) {u v a b : V} (p : G.Path u v) :
    s(a,b) ∈ p.val.edges ↔ ¬ (G.deleteEdges {s(a,b)}).Reachable u v := by
  classical
  constructor
  · intro he h
    obtain ⟨q,hq⟩ := reachable_deleteEdges_iff_exists_walk.mp h
    have hqp : q.toPath = p := hG.isAcyclic.path_unique _ _
    have heq : s(a,b) ∈ q.toPath.val.edges := hqp.symm ▸ he
    exact hq (q.edges_toPath_subset_edges heq)
  · exact fun h => p.val.mem_edges_of_not_reachable_deleteEdges h

#print axioms tree_path_uses_edge_iff
end C5GeneralTrees
