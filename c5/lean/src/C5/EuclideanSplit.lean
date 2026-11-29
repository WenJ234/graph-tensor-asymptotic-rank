import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace C5Euclidean
open scoped BigOperators

/-- The scalar inequality in §7.2: the alternating-cut total already implies
the Euclidean test for every exponent and endpoint separation probability. -/
theorem fixed_split_scalar {A : Type*} [Fintype A] (n p s : ℝ) (r : A → ℝ)
    (hn : 1 ≤ n) (hp : p ≤ 1) (hs : s ≤ 2+p)
    (hr : ∀ i, 0 < r i ∧ r i ≤ n) (hcut : n^3 ≤ ∑ i, r i) :
    n^s ≤ ∑ i, (r i)^p := by
  have hn0 : 0 < n := by linarith
  have hnz : 0 ≤ n^(p-1) := by positivity
  calc
    n^s ≤ n^(2+p) := Real.rpow_le_rpow_of_exponent_le hn hs
    _ = n^(p-1) * n^3 := by
      rw [show 2+p = (p-1)+3 by ring, Real.rpow_add hn0]
      norm_num
    _ ≤ n^(p-1) * ∑ i, r i := mul_le_mul_of_nonneg_left hcut hnz
    _ = ∑ i, n^(p-1) * r i := Finset.mul_sum ..
    _ ≤ ∑ i, (r i)^p := by
      apply Finset.sum_le_sum
      intro i _
      have hle := Real.rpow_le_rpow_of_nonpos (hr i).1 (hr i).2 (show p-1 ≤ 0 by linarith)
      have hh := mul_le_mul_of_nonneg_right hle (hr i).1.le
      simpa only [← Real.rpow_add_one (hr i).1.ne', sub_add_cancel] using hh

#print axioms fixed_split_scalar
end C5Euclidean
