import C5.CentroidPartition
import C5.TreeCentroidMass

namespace C5GeneralTrees
open scoped BigOperators

/-- Push a partition of the original branch indices to a three-part partition
of the actual cycle labels. Zero-mass original branches are harmless, but
none of the three final bins is empty because the total exceeds twice k. -/
theorem centroid_pack_labels {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (b : V → I) (k : ℕ) (hcard : Fintype.card V = 2*k+1)
    (hb : ∀ i, (Finset.univ.filter fun x => b x = i).card ≤ k) :
    ∃ b' : V → Fin 3,
      (∀ j, 1 ≤ (Finset.univ.filter fun x => b' x = j).card ∧
        (Finset.univ.filter fun x => b' x = j).card ≤ k) ∧
      ∀ x y, b x = b y → b' x = b' y := by
  classical
  let w (i : I) := (Finset.univ.filter fun x => b x = i).card
  have hsum : ∑ i, w i = 2*k+1 := by
    change (∑ i, (Finset.univ.filter (fun x => b x=i)).card) = 2*k+1
    rw [← hcard]
    exact (Finset.card_eq_sum_card_fiberwise (t:=(Finset.univ : Finset I))
      (f:=b) (s:=Finset.univ) (fun x _ => Finset.mem_univ _)).symm
  obtain ⟨P,hP,hweight⟩ := centroid_pack_three k w hsum hb
  let e : P.parts ≃ Fin 3 := P.parts.equivFin.trans (finCongr hP)
  let P' (i : I) : P.parts := ⟨P.part i, P.part_mem.2 (Finset.mem_univ _)⟩
  let b' (v : V) := e (P' (b v))
  let count (j : Fin 3) := (Finset.univ.filter fun x => b' x = j).card
  have mem_eq (v : V) (j : Fin 3) : b' v = j ↔ b v ∈ (e.symm j).val := by
    change e (P' (b v)) = j ↔ _
    rw [← e.eq_symm_apply]
    constructor
    · intro h
      exact (P.part_eq_iff_mem (e.symm j).property).mp (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext ((P.part_eq_iff_mem (e.symm j).property).mpr h)
  have hcount (j : Fin 3) : count j = ∑ i ∈ (e.symm j).val, w i := by
    let F := (e.symm j).val
    change (Finset.univ.filter (fun x => b' x=j)).card = ∑ i ∈ F, w i
    rw [show (Finset.univ.filter fun x => b' x=j) =
        F.biUnion (fun i => Finset.univ.filter fun x => b x=i) by
      ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,mem_eq,F]
      exact ⟨fun hx => ⟨b x,hx,rfl⟩, by rintro ⟨_,hi,rfl⟩; exact hi⟩]
    rw [Finset.card_biUnion]
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro v hv hu
    exact hne ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hu).2)
  have hmax (j : Fin 3) : count j ≤ k := by
    rw [hcount]
    exact hweight _ (e.symm j).property
  have htotal : ∑ j, count j = 2*k+1 := by
    change (∑ j, (Finset.univ.filter (fun x => b' x=j)).card) = 2*k+1
    rw [← hcard]
    exact (Finset.card_eq_sum_card_fiberwise (t:=(Finset.univ : Finset (Fin 3)))
      (f:=b') (s:=Finset.univ) (fun x _ => Finset.mem_univ _)).symm
  refine ⟨b',fun j => ⟨?_,hmax j⟩,fun x y h => congrArg (fun i => e (P' i)) h⟩
  by_contra! hj
  change count j < 1 at hj
  have H := Finset.sum_erase_add (s:=(Finset.univ : Finset (Fin 3)))
    (f:=count) (Finset.mem_univ j)
  have hcard₂ : (Finset.univ.erase j).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; decide
  have hsum₂ : ∑ i ∈ Finset.univ.erase j, count i ≤ 2*k := by
    simpa [hcard₂] using (Finset.sum_le_sum (s:=Finset.univ.erase j)
      (fun i _ => hmax i) : ∑ i ∈ Finset.univ.erase j, count i ≤
        ∑ _ ∈ Finset.univ.erase j, k)
  omega

#print axioms centroid_pack_labels
end C5GeneralTrees
