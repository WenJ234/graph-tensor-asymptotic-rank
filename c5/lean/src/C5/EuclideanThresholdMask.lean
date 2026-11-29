import C5.EuclideanCutAverages
import Mathlib.Data.Finset.Max

namespace C5Euclidean
variable {I : Type} [Fintype I]

noncomputable def thresholdMask (a : I → ℝ) (t : ℝ) : I → Bool :=
  fun i => decide (t < a i)

def trueSites (A : I → Bool) : Finset I := Finset.univ.filter (fun i => A i = true)
def falseSites (A : I → Bool) : Finset I := Finset.univ.filter (fun i => A i = false)

theorem threshold_mask_interval (a : I → ℝ) (A : I → Bool) (t : ℝ)
    (ht : (trueSites A).Nonempty) (hf : (falseSites A).Nonempty) :
    thresholdMask a t = A ↔
      (falseSites A).sup' hf a ≤ t ∧ t < (trueSites A).inf' ht a := by
  classical
  rw [Finset.sup'_le_iff,Finset.lt_inf'_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      have H := congrFun h i
      have Hi : A i = false := by simpa [falseSites] using hi
      have c : ¬ t<a i := by simpa [thresholdMask,Hi] using H
      exact le_of_not_gt c
    · intro i hi
      have H := congrFun h i
      have Hi : A i = true := by simpa [trueSites] using hi
      simpa [thresholdMask,Hi] using H
  · rintro ⟨hf',ht'⟩
    funext i
    cases hc : A i
    · have H := hf' i (by simp [falseSites,hc])
      simp [thresholdMask,hc,not_lt_of_ge H]
    · have H := ht' i (by simp [trueSites,hc])
      simp [thresholdMask,hc,H]

theorem threshold_separates_iff (a : I → ℝ) (i j : I) (t : ℝ) :
    thresholdMask a t i ≠ thresholdMask a t j ↔
      min (a i) (a j) ≤ t ∧ t < max (a i) (a j) := by
  rcases le_total (a i) (a j) with h | h
  · rw [min_eq_left h,max_eq_right h]
    by_cases hi : t < a i
    · have hj : t < a j := hi.trans_le h
      simp [thresholdMask,hi,hj,not_le_of_gt hi]
    · simp [thresholdMask,hi,le_of_not_gt hi]
  · rw [min_eq_right h,max_eq_left h]
    by_cases hj : t < a j
    · have hi : t < a i := hj.trans_le h
      simp [thresholdMask,hi,hj,not_le_of_gt hj]
    · simp [thresholdMask,hj,le_of_not_gt hj]

#print axioms threshold_mask_interval
#print axioms threshold_separates_iff
end C5Euclidean
