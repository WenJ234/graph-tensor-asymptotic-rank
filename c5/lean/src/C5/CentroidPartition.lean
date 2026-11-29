import C5.CentroidMerge
import Mathlib.Order.Partition.Finpartition

namespace C5GeneralTrees
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem centroid_merge_parts (P : Finpartition (Finset.univ : Finset I))
    (A B : Finset I) (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∃ Q : Finpartition (Finset.univ : Finset I),
      Q.parts = insert (A ∪ B) ((P.parts.erase A).erase B) ∧
        Q.parts.card < P.parts.card := by
  classical
  let L := (P.parts.erase A).erase B
  let M := A ∪ B
  have ha := P.nonempty_of_mem_parts hA
  have hb := P.nonempty_of_mem_parts hB
  have hL {D : Finset I} (hD : D ∈ L) : D ≠ A ∧ D ≠ B ∧ D ∈ P.parts := by
    simp only [L,Finset.mem_erase] at hD
    exact ⟨hD.2.1,hD.1,hD.2.2⟩
  have hML : M ∉ L := by
    intro hh
    obtain ⟨x,hx⟩ := ha
    have hM : M = A := P.eq_of_mem_parts (hL hh).2.2 hA (Finset.mem_union_left _ hx) hx
    exact (hL hh).1 hM
  have hcover (i : I) : ∃! D, D ∈ insert M L ∧ i ∈ D := by
    obtain ⟨D,hD,hi⟩ := P.exists_mem (Finset.mem_univ i)
    let E := if D=A ∨ D=B then M else D
    have hE : E ∈ insert M L ∧ i ∈ E := by
      dsimp [E]
      split
      · rename_i hh
        refine ⟨Finset.mem_insert_self _ _,?_⟩
        rcases hh with rfl | rfl
        · exact Finset.mem_union_left _ hi
        · exact Finset.mem_union_right _ hi
      · rename_i hh
        exact ⟨Finset.mem_insert_of_mem (by simpa [L,Finset.mem_erase] using
          ⟨fun h => hh (Or.inr h),fun h => hh (Or.inl h),hD⟩),hi⟩
    refine ⟨E,hE,?_⟩
    rintro F ⟨hF,hFi⟩
    rcases Finset.mem_insert.mp hF with rfl | hf
    · rcases Finset.mem_union.mp hFi with hiA | hiB
      · simp [E,P.eq_of_mem_parts hD hA hi hiA]
      · simp [E,P.eq_of_mem_parts hD hB hi hiB]
    · have e : D=F := P.eq_of_mem_parts hD (hL hf).2.2 hi hFi
      subst F
      simp [E,(hL hf).1,(hL hf).2.1]
  have hne : ∅ ∉ insert M L := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · obtain ⟨x,hx⟩ := ha
      have hm : x ∈ M := Finset.mem_union_left _ hx
      rw [← he] at hm
      exact Finset.notMem_empty x hm
    · exact P.empty_notMem_parts (hL he).2.2
  let Q : Finpartition (Finset.univ : Finset I) :=
    Finpartition.ofExistsUnique (insert M L) (fun _ _ => Finset.subset_univ _) (fun i _ => hcover i) hne
  refine ⟨Q,rfl,?_⟩
  change (insert M L).card < P.parts.card
  have hB' : B ∈ P.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm,hB⟩
  rw [Finset.card_insert_of_notMem hML]
  dsimp only [L]
  rw [Finset.card_erase_of_mem hB',Finset.card_erase_of_mem hA]
  have hcard := Finset.card_pos.mpr ⟨B,hB'⟩
  rw [Finset.card_erase_of_mem hA] at hcard
  omega

/-- The small branches at a mass centroid fit into exactly three bins;
a branch index remains indivisible, including singleton root labels. -/
theorem centroid_pack_three (k : ℕ) (w : I → ℕ)
    (htot : ∑ i, w i = 2*k+1) (hw : ∀ i, w i ≤ k) :
    ∃ P : Finpartition (Finset.univ : Finset I),
      P.parts.card = 3 ∧ ∀ A ∈ P.parts, (∑ i ∈ A, w i) ≤ k := by
  classical
  let Valid (n : ℕ) := ∃ P : Finpartition (Finset.univ : Finset I),
    P.parts.card = n ∧ ∀ A ∈ P.parts, (∑ i ∈ A, w i) ≤ k
  have hn : ∃ n, Valid n := by
    let P : Finpartition (Finset.univ : Finset I) := ⊥
    refine ⟨P.parts.card,P,rfl,?_⟩
    intro A hA
    change A ∈ Finset.univ.map _ at hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hA
    simpa using hw i
  obtain ⟨P,hP,hbound⟩ := Nat.find_spec hn
  let W (A : Finset I) := ∑ i ∈ A, w i
  have hsum : ∑ A ∈ P.parts, W A = 2*k+1 := by
    dsimp only [W]
    calc
      _ = ∑ i ∈ P.parts.biUnion id, w i := by
        simpa only [id_eq] using (Finset.sum_biUnion (f:=w) P.supIndep.pairwiseDisjoint).symm
      _ = _ := by rw [P.biUnion_parts]; exact htot
  have hlow : 3 ≤ P.parts.card := by
    have H : ∑ A ∈ P.parts, W A ≤ P.parts.card*k := by
      simpa using (Finset.sum_le_sum (s:=P.parts) hbound :
        (∑ A ∈ P.parts, W A) ≤ ∑ _ ∈ P.parts, k)
    rw [hsum] at H
    by_contra! h
    have g := Nat.mul_le_mul_right k (show P.parts.card ≤ 2 by omega)
    omega
  have hhigh : P.parts.card ≤ 3 := by
    by_contra! h
    have hp : ∑ A : P.parts, W A.val ≤ 2*k+1 := by
      rw [Finset.sum_coe_sort,hsum]
    obtain ⟨A,B,hAB,hW⟩ := centroid_mergeable_in_large_family k (fun A : P.parts => W A.val) hp
      (by simpa using (show 4 ≤ P.parts.card by omega))
    have hab : A.val ≠ B.val := fun e => hAB (Subtype.ext e)
    obtain ⟨Q,hQ,hQcard⟩ := centroid_merge_parts P A.val B.val A.property B.property hab
    have hV : Valid Q.parts.card := by
      refine ⟨Q,rfl,?_⟩
      intro C hC
      rw [hQ] at hC
      rcases Finset.mem_insert.mp hC with rfl | hh
      · have hd : Disjoint A.val B.val := P.disjoint A.property B.property hab
        rw [Finset.sum_union hd]
        exact hW
      · exact hbound C (Finset.erase_subset _ _ (Finset.erase_subset _ _ hh))
    have hmin := Nat.find_min' hn hV
    omega
  exact ⟨P,by omega,hbound⟩

#print axioms centroid_pack_three
end C5GeneralTrees
