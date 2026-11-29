import C5.TreeMassBound
import Mathlib.Algebra.BigOperators.Field

namespace C5GeneralTrees
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

def treeCutDistance (S : E → V → Bool) (w : E → ℝ) (u v : V) : ℝ :=
  ∑ e, if S e u ≠ S e v then w e else 0

private theorem mass_pair_cut (S : V → Bool) (p : V → ℝ)
    (hnorm : ∑ v, p v = 1) :
    (∑ u, ∑ v, if S u ≠ S v then p u * p v else 0) =
      2 * (∑ v, if S v then p v else 0) * (1 - ∑ v, if S v then p v else 0) := by
  classical
  let a (v : V) := if S v then p v else 0
  let b (v : V) := if S v then 0 else p v
  have hab (u v : V) : (if S u ≠ S v then p u * p v else 0) =
      a u * b v + b u * a v := by
    cases hu : S u <;> cases hv : S v <;> simp [a,b,hu,hv]
  have ht (v : V) : a v + b v = p v := by
    cases hv : S v <;> simp [a,b,hv]
  have htotal : (∑ v, a v) + (∑ v, b v) = 1 := by
    rw [← Finset.sum_add_distrib]
    simpa only [ht] using hnorm
  change _ = 2 * (∑ v, a v) * (1 - ∑ v, a v)
  simp_rw [hab, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ v, b v) = 1 - ∑ v, a v by linarith]
  ring

/-- Double counting the tree edges separating each weighted pair. -/
theorem weighted_tree_cut_sum (S : E → V → Bool) (w : E → ℝ) (p : V → ℝ)
    (hnorm : ∑ v, p v = 1) :
    (∑ u, ∑ v, p u * p v * treeCutDistance S w u v) =
      ∑ e, w e * (2 * (∑ v, if S e v then p v else 0) *
        (1 - ∑ v, if S e v then p v else 0)) := by
  classical
  unfold treeCutDistance
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h (u v : V) :
      (if S e u ≠ S e v then p u * p v * w e else 0) =
        w e * (if S e u ≠ S e v then p u * p v else 0) := by split <;> simp [mul_comm]
  simp_rw [h, ← Finset.mul_sum]
  rw [mass_pair_cut _ _ hnorm]
  have h2 (v : V) : (if S e v then 2 * p v else 0) = 2 * (if S e v then p v else 0) := by
    split <;> simp
  simp_rw [h2, ← Finset.mul_sum]

/-- The edgewise centroid budget, transferred to the weighted wire objective.
The ordered-pair copositive normalization is the paper's inequality (4). -/
theorem centroid_cut_bound (S : E → V → Bool) (w : E → ℝ) (p : V → ℝ)
    (next : V → V) (k : ℝ)
    (hnorm : ∑ v, p v = 1) (hw : ∀ e, 0 ≤ w e)
    (hpc : 2 * (∑ u, ∑ v, p u * p v * treeCutDistance S w u v) ≤ 1)
    (hbudget : ∀ e, (∑ u, if S e u ≠ S e (next u) then (1 : ℝ) else 0) ≤
       4 * value k * (∑ v, if S e v then p v else 0) *
        (1 - ∑ v, if S e v then p v else 0))
    (hk : 1 ≤ k) :
    (∑ u, treeCutDistance S w u (next u)) ≤ value k := by
  classical
  have hv : 0 ≤ value k := by
    unfold value
    have hpos : 0 ≤ 1/(4*(2*k-1)) := div_nonneg zero_le_one (by linarith)
    linarith
  have hpair := weighted_tree_cut_sum S w p hnorm
  calc
    (∑ u, treeCutDistance S w u (next u)) =
        ∑ e, w e * (∑ u, if S e u ≠ S e (next u) then (1 : ℝ) else 0) := by
      unfold treeCutDistance
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    _ ≤ ∑ e, w e * (4 * value k * (∑ v, if S e v then p v else 0) *
        (1 - ∑ v, if S e v then p v else 0)) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hbudget e) (hw e))
    _ = 2 * value k * (∑ u, ∑ v, p u * p v * treeCutDistance S w u v) := by
      rw [hpair, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    _ ≤ value k := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hpc)]

#print axioms weighted_tree_cut_sum
#print axioms centroid_cut_bound
end
end C5GeneralTrees
