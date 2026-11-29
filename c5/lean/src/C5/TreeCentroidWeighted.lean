import C5.CentroidPackLabels
import C5.TreeCentroidComponents
import C5.TreeRootCut

namespace C5GeneralTrees
open SimpleGraph
open OAI.HyperbolicObstruction.PlanarRecursion
open scoped BigOperators
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Boolean direction of each tree edge relative to the root.
A repeated label is handled just like any other occurrence. -/
def treeLabelCuts (G : SimpleGraph V) (r : V) (p : I → V)
    (e : G.edgeSet) (i : I) : Bool := by
  classical
  exact decide (¬ (G.deleteEdges {e.val}).Reachable r (p i))

theorem tree_label_cuts_disagree_iff (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (p : I → V) (e : G.edgeSet) (i j : I) (q : G.Path (p i) (p j)) :
    treeLabelCuts G r p e i ≠ treeLabelCuts G r p e j ↔ e.val ∈ q.val.edges := by
  classical
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab := G.mem_edgeSet.mp he
    have hiff := tree_deleted_edge_root_iff G hG hab r (p i) (p j)
    rw [tree_path_uses_edge_iff G hG q]
    unfold treeLabelCuts
    dsimp only at *
    by_cases hri : (G.deleteEdges {s(a,b)}).Reachable r (p i) <;>
      by_cases hrj : (G.deleteEdges {s(a,b)}).Reachable r (p j) <;>
      simp_all

/-- The value of the finite tree metric is bounded for arbitrary repeated
sites and arbitrary nonnegative edge lengths. The cardinalities refer to
labels, not to distinct sites. -/
theorem finite_tree_cycle_cut_upper (G : SimpleGraph V) (hG : G.IsTree)
    [Fintype G.edgeSet] (p : I → V) (w : G.edgeSet → ℝ) (next : I ≃ I) (k : ℕ)
    (hk : 1 ≤ k) (hm : Fintype.card I = 2*k+1) (hw : ∀ e, 0 ≤ w e)
    (hcopo : ∀ (r : V) (prob : I → ℝ), (∀ i, 0 ≤ prob i) → (∑ i,prob i)=1 →
      2*(∑ i,∑ j,prob i*prob j*treeCutDistance (treeLabelCuts G r p) w i j) ≤ 1) :
    ∃ r, (∑ i, treeCutDistance (treeLabelCuts G r p) w i (next i)) ≤ value k := by
  classical
  obtain ⟨r,hr⟩ := labeled_tree_component_centroid G hG p k hm
  let H := G.deleteIncidenceSet r
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let b (i : I) : I ⊕ H.ConnectedComponent :=
    if p i = r then Sum.inl i else Sum.inr (H.connectedComponentMk (p i))
  have hb (j : I ⊕ H.ConnectedComponent) :
      (Finset.univ.filter (fun x => b x = j)).card ≤ k := by
    cases j with
    | inl j =>
      apply (Finset.card_le_card (t:={j}) ?_).trans (by simpa using hk)
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,b] at hi
      split at hi <;> simpa using hi
    | inr C =>
      by_cases hc : C = H.connectedComponentMk r
      · suffices H0 : (Finset.univ.filter fun x => b x = Sum.inr C) = ∅ by simp [H0]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,b] at hi
        split at hi
        · contradiction
        · rename_i hn
          exact hn ((deleteIncidence_center_component_iff G r (p i)).mp
            (by simpa [H,hc] using hi))
      · apply (Finset.card_le_card ?_).trans (hr C hc)
        intro i hi
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,b] at hi
        split at hi
        · contradiction
        · simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hi
  obtain ⟨b',hb',hb_eq⟩ := centroid_pack_labels b k hm hb
  refine ⟨r,tree_cycle_centroid_upper (treeLabelCuts G r p) w next k b'
    (by exact_mod_cast hk) (by exact_mod_cast hm) ?_ ?_ hw (hcopo r) ?_⟩
  · intro j
    rw [Fintype.card_subtype]
    exact_mod_cast (hb' j).1
  · intro j
    rw [Fintype.card_subtype]
    exact_mod_cast (hb' j).2
  · intro e
    by_cases hh : ∃ i, treeLabelCuts G r p e i = true
    · obtain ⟨i,hi⟩ := hh
      refine ⟨b' i,fun j hj => hb_eq j i ?_⟩
      obtain ⟨e,he⟩ := e
      induction e using Sym2.ind with
      | h x y =>
        have hx : ¬ (G.deleteEdges {s(x,y)}).Reachable r (p i) := of_decide_eq_true hi
        have hy : ¬ (G.deleteEdges {s(x,y)}).Reachable r (p j) := of_decide_eq_true hj
        have hix : p i ≠ r := by rintro h; exact hx (h.symm ▸ SimpleGraph.Reachable.rfl)
        have hjx : p j ≠ r := by rintro h; exact hy (h.symm ▸ SimpleGraph.Reachable.rfl)
        have heq := tree_edge_far_side_same_component G hG (G.mem_edgeSet.mp he) r
          (p j) (p i) hy hx
        simp [b,hix,hjx,H,heq]
    · exact ⟨0,fun j hj => (hh ⟨j,hj⟩).elim⟩

/-- Path weight sums use each genuinely traversed edge once; a tree path
is simple. The choice of path is unique by acyclicity. -/
def finiteTreePathDistance (G : SimpleGraph V) (hG : G.IsTree)
    [Fintype G.edgeSet] (w : G.edgeSet → ℝ) (u v : V) : ℝ := by
  classical
  let path := (Classical.choice (hG.connected.preconnected u v)).toPath
  exact ∑ e, if e.val ∈ path.val.edges then w e else 0

theorem tree_label_cutDistance_eq (G : SimpleGraph V) (hG : G.IsTree)
    [Fintype G.edgeSet] (r : V) (p : I → V) (w : G.edgeSet → ℝ) (i j : I) :
    treeCutDistance (treeLabelCuts G r p) w i j = finiteTreePathDistance G hG w (p i) (p j) := by
  classical
  unfold treeCutDistance finiteTreePathDistance
  apply Finset.sum_congr rfl
  intro e _
  exact if_congr (tree_label_cuts_disagree_iff G hG r p e i j _) rfl rfl

/-- Theorem 5.1 upper bound for a finite weighted tree realization of
the wire distances. It uses the actual centroid, not a universal assumption
that a three-branch partition exists. -/
theorem finite_tree_cycle_upper (G : SimpleGraph V) (hG : G.IsTree)
    [Fintype G.edgeSet] (p : I → V) (w : G.edgeSet → ℝ) (next : I ≃ I) (k : ℕ)
    (hk : 1 ≤ k) (hm : Fintype.card I = 2*k+1) (hw : ∀ e, 0 ≤ w e)
    (hcopo : ∀ prob : I → ℝ, (∀ i, 0 ≤ prob i) → (∑ i,prob i)=1 →
      2*(∑ i,∑ j,prob i*prob j*finiteTreePathDistance G hG w (p i) (p j)) ≤ 1) :
    (∑ i,finiteTreePathDistance G hG w (p i) (p (next i))) ≤ value k := by
  obtain ⟨r,hr⟩ := finite_tree_cycle_cut_upper G hG p w next k hk hm hw
    (fun r prob hp hnorm => by
      simpa only [tree_label_cutDistance_eq G hG] using hcopo prob hp hnorm)
  simpa only [tree_label_cutDistance_eq G hG] using hr

#print axioms finite_tree_cycle_upper
#print axioms tree_label_cuts_disagree_iff
#print axioms finite_tree_cycle_cut_upper
end
end C5GeneralTrees
