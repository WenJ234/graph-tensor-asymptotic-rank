import C5.EuclideanThresholdPartition

namespace C5Euclidean
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I]

theorem gap_mass_nonneg (a : I → ℝ) (A : ProperMask I) :
    0 ≤ scalarGapMass a A := le_max_right _ _

private theorem proper_of_pair (M : I → Bool) (i j : I) (h : M i ≠ M j) :
    IsProperMask M := by
  cases hi : M i <;> cases hj : M j
  · exact (h (hi.trans hj.symm)).elim
  · exact ⟨⟨j,by simp [trueSites,hj]⟩,⟨i,by simp [falseSites,hi]⟩⟩
  · exact ⟨⟨i,by simp [trueSites,hi]⟩,⟨j,by simp [falseSites,hj]⟩⟩
  · exact (h (hi.trans hj.symm)).elim

private theorem normalize_diff (x y : ℝ) :
    max (max x y - min x y) 0 = |x-y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,min_eq_right h,max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]

theorem scalar_gap_pair (a : I → ℝ) (i j : I) :
    separation (scalarGapMass a) (fun A => A.val i) (fun A => A.val j) =
      |a i-a j| := by
  classical
  let s : Finset (ProperMask I) := Finset.univ.filter fun A => A.val i ≠ A.val j
  have E (t : ℝ) : t ∈ Set.Ico (min (a i) (a j)) (max (a i) (a j)) ↔
      ∃ A ∈ s, thresholdMask a t = A.val := by
    change _ ∧ _ ↔ _
    rw [← threshold_separates_iff]
    constructor
    · intro h
      refine ⟨⟨thresholdMask a t,proper_of_pair (thresholdMask a t) i j h⟩,?_,rfl⟩
      simp [s,h]
    · rintro ⟨A,hA,h⟩
      have h' : A.val i ≠ A.val j := by simpa [s] using hA
      rw [h]
      exact h'
  have H : separation (scalarGapMass a) (fun A => A.val i) (fun A => A.val j) =
      ∑ A ∈ s, scalarGapMass a A := by
    unfold separation
    rw [show s = Finset.univ.filter (fun A : ProperMask I => A.val i ≠ A.val j) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : A.val i = A.val j <;> simp [cross,h]
  rw [H,threshold_scalar_partition _ _ _ _ E,normalize_diff]

theorem scalar_gap_total [Nonempty I] (a : I → ℝ) :
    (∑ A, scalarGapMass a A) =
      (Finset.univ : Finset I).sup' Finset.univ_nonempty a -
        (Finset.univ : Finset I).inf' Finset.univ_nonempty a := by
  classical
  let U := (Finset.univ : Finset I).sup' Finset.univ_nonempty a
  let L := (Finset.univ : Finset I).inf' Finset.univ_nonempty a
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset I)) Finset.univ_nonempty a
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset I)) Finset.univ_nonempty a
  change U = a j at hj'
  change L = a i at hi'
  have hl (i : I) : L ≤ a i := Finset.inf'_le _ (Finset.mem_univ i)
  have hu (i : I) : a i ≤ U := Finset.le_sup' _ (Finset.mem_univ i)
  change _ = U - L
  apply (threshold_scalar_partition a Finset.univ L U ?_).trans
  · exact max_eq_left (sub_nonneg.mpr ((hl i).trans (hu i)))
  · intro t
    constructor
    · intro ht
      have h : thresholdMask a t i ≠ thresholdMask a t j := by
        have hL : a i ≤ t := by simpa only [hi'] using ht.1
        have hU : t < a j := by simpa only [hj'] using ht.2
        simp [thresholdMask,not_lt_of_ge hL,hU]
      exact ⟨⟨thresholdMask a t,proper_of_pair (thresholdMask a t) i j h⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨A,_,hA⟩
      obtain ⟨i,hi⟩ := A.property.2
      obtain ⟨j,hj⟩ := A.property.1
      have hfalse : thresholdMask a t i = false := by
        rw [hA]
        simpa [falseSites] using hi
      have htrue : thresholdMask a t j = true := by
        rw [hA]
        simpa [trueSites] using hj
      have hleft : a i ≤ t := by
        exact le_of_not_gt (by simpa [thresholdMask] using hfalse)
      have hright : t < a j := by simpa [thresholdMask] using htrue
      exact ⟨(hl i).trans hleft,hright.trans_le (hu j)⟩

#print axioms scalar_gap_total
#print axioms scalar_gap_pair
end
end C5Euclidean
