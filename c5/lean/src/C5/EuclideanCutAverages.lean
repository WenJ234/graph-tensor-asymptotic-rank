import C5.EuclideanSplit

namespace C5Euclidean
open scoped BigOperators

def cross (x y : Bool) : ℝ := if x = y then 0 else 1

theorem five_cut_count (x0 x1 x2 x3 x4 : Bool) :
    cross x0 x1 + cross x1 x2 + cross x2 x3 + cross x3 x4 + cross x4 x0 ≤ 4 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> norm_num [cross]

theorem path_cut_count (x2 x3 x4 x0 : Bool) :
    cross x2 x3 + cross x3 x4 + cross x4 x0 ≤ 2 + cross x2 x0 := by
  cases x2 <;> cases x3 <;> cases x4 <;> cases x0 <;> norm_num [cross]

variable {A : Type} [Fintype A]

def separation (w : A → ℝ) (x y : A → Bool) : ℝ := ∑ a, w a * cross (x a) (y a)

/-- Given normalized nonnegative threshold-cut weights, the five-cycle
sum of separation probabilities is at most four. -/
theorem five_cut_average (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hOne : ∑ a, w a = 1) (x0 x1 x2 x3 x4 : A → Bool) :
    separation w x0 x1 + separation w x1 x2 + separation w x2 x3 +
      separation w x3 x4 + separation w x4 x0 ≤ 4 := by
  unfold separation
  simp only [← Finset.sum_add_distrib, ← mul_add]
  calc
    _ ≤ ∑ a, w a * 4 := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (five_cut_count (x0 a) (x1 a) (x2 a) (x3 a) (x4 a)) (hw a)
    _ = 4 := by rw [← Finset.sum_mul, hOne, one_mul]

/-- The path bound in (15), phrased for the finitely many distinct cuts
after grouping any threshold distribution by its partition. -/
theorem path_cut_average (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hOne : ∑ a, w a = 1) (x2 x3 x4 x0 : A → Bool) :
    separation w x2 x3 + separation w x3 x4 + separation w x4 x0 ≤
      2 + separation w x2 x0 := by
  unfold separation
  simp only [← Finset.sum_add_distrib, ← mul_add]
  calc
    _ ≤ ∑ a, w a * (2 + cross (x2 a) (x0 a)) := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (path_cut_count (x2 a) (x3 a) (x4 a) (x0 a)) (hw a)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hOne, one_mul]

#print axioms five_cut_average
#print axioms path_cut_average
end C5Euclidean
