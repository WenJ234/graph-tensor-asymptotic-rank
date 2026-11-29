import Mathlib

namespace C5GeneralTrees
open scoped BigOperators

/-- Positive integral branch loads of an odd total can be packed into three
centroid bins by pair mergers. The obstruction to further merging cannot
have four branches: two disjoint pairs would already exceed the total. -/
theorem centroid_four_mergeable (k : ℕ) (w : Fin 4 → ℕ)
    (h : ∑ i, w i ≤ 2*k+1) :
    w 0+w 1 ≤ k ∨ w 2+w 3 ≤ k := by
  have H : w 0 + w 1 + w 2 + w 3 ≤ 2*k+1 := by
    simpa only [Fin.sum_univ_four, ← Nat.add_assoc] using h
  omega

/-- The original degree-three reduction can be bypassed if the partitions
of labels into bins are minimized. Any four disjoint bins admit a merger. -/
theorem centroid_mergeable_in_large_family {I : Type*} [Fintype I]
    (k : ℕ) (w : I → ℕ) (h : ∑ i, w i ≤ 2*k+1)
    (hcard : 4 ≤ Fintype.card I) :
    ∃ i j, i ≠ j ∧ w i+w j ≤ k := by
  classical
  let f : Fin 4 ↪ I := (Fin.castLEEmb hcard).trans (Fintype.equivFin I).symm.toEmbedding
  have h₄ : ∑ i : Fin 4, w (f i) ≤ 2*k+1 := by
    apply le_trans _ h
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => Nat.zero_le (w j))
  rcases centroid_four_mergeable k (fun i => w (f i)) h₄ with h₄ | h₄
  · exact ⟨f 0,f 1,fun e => (by decide : (0:Fin 4) ≠ 1) (f.injective e),h₄⟩
  · exact ⟨f 2,f 3,fun e => (by decide : (2:Fin 4) ≠ 3) (f.injective e),h₄⟩

#print axioms centroid_mergeable_in_large_family
end C5GeneralTrees
