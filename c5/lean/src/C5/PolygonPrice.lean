import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace C5Placement

/-- Strict spectral-price separation once the two regular-polygon evaluations
in Proposition 7.1 have been established. -/
theorem polygon_price_separates (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (h : n ^ (2 : ℝ) > m ^ m) :
    m * n ^ (2 * (m - 1) / m) < n ^ (2 : ℝ) := by
  have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ m ^ m) h
    (one_div_pos.mpr hm)
  rw [← Real.rpow_mul hm.le, ← Real.rpow_mul hn.le] at hroot
  have hmul : m * (1 / m) = 1 := by field_simp
  rw [hmul, Real.rpow_one] at hroot
  calc
    m * n ^ (2 * (m - 1) / m) <
        n ^ (2 * (1 / m)) * n ^ (2 * (m - 1) / m) :=
      mul_lt_mul_of_pos_right hroot (Real.rpow_pos_of_pos hn _)
    _ = n ^ (2 : ℝ) := by
      rw [← Real.rpow_add hn]
      congr 1
      field_simp
      <;> ring

#print axioms polygon_price_separates
end C5Placement
