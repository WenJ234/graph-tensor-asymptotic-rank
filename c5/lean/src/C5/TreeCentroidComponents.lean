import OAI.Geometry.HyperbolicGroups.TreeCentroidComponents

namespace C5GeneralTrees
open OAI.HyperbolicObstruction.PlanarRecursion
open scoped BigOperators Classical

/-- Apply the pinned weighted tree separator to the actual label
multiplicities. In an odd-length cycle each non-root branch contains at
most k of the 2k+1 labels, even when several labels share a site. -/
theorem labeled_tree_component_centroid {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] (G : SimpleGraph V) (hG : G.IsTree) (p : I → V)
    (k : ℕ) (hm : Fintype.card I = 2*k+1) :
    ∃ v : V, ∀ C : (G.deleteIncidenceSet v).ConnectedComponent,
      C ≠ (G.deleteIncidenceSet v).connectedComponentMk v →
      (Finset.univ.filter (fun i => p i ∈ C.supp)).card ≤ k := by
  classical
  let mass (v : V) := ∑ i : I, if p i = v then (1:ℝ) else 0
  have hmass (v : V) : 0 ≤ mass v := by
    apply Finset.sum_nonneg
    intro i _
    split <;> norm_num
  have count (s : Finset V) : ∑ v ∈ s, mass v =
      ((Finset.univ.filter (fun i : I => p i ∈ s)).card : ℝ) := by
    unfold mass
    rw [Finset.sum_comm]
    calc
      (∑ i : I, ∑ v ∈ s, if p i = v then (1 : ℝ) else 0) =
          ∑ i : I, if p i ∈ s then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [eq_comm] using Finset.sum_ite_eq' s (p i) (fun _ => (1:ℝ))
      _ = _ := by simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨v,hv⟩ := weighted_tree_component_separator G hG mass hmass
  use v
  intro C hC
  have h := hv C hC
  rw [count C.supp.toFinset, count Finset.univ] at h
  simp only [Set.mem_toFinset, Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h
  have h' : 2*(Finset.univ.filter (fun i : I => p i ∈ C.supp)).card ≤ 2*k+1 := by
    rw [← hm]
    exact_mod_cast h
  omega

#print axioms labeled_tree_component_centroid
end C5GeneralTrees
