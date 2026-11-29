import C5.GeneralRectangle

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks
noncomputable section

theorem omega_one_one_flat (F : Type) [Field F] (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    formalOmega F 1 1 t = 2+(max (2*t-1) 0)^2/(4*t) := by
  rw [rectangular_exponent]
  dsimp only
  rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_left ht,
    max_eq_left ht',max_self,min_eq_right ht',min_eq_right ht']
  rw [show (1:ℝ)+1+t-1-t=1 by ring]
  norm_num <;> ring

theorem omega_one_one_large (F : Type) [Field F] (t : ℝ) (ht : 1 ≤ t) :
    formalOmega F 1 1 t = t+1+1/(4*t) := by
  rw [rectangular_exponent]
  dsimp only
  rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1),
    max_eq_left (show 0 ≤ t by linarith),max_eq_right ht,max_eq_right ht,
    min_eq_left ht,min_self]
  rw [show (1:ℝ)+1+t-t-1=1 by ring,show (t+1)*1-t*1=1 by ring]
  norm_num

theorem omega_one_one_eq_two_iff (F : Type) [Field F] (t : ℝ) (ht : 0 ≤ t) :
    formalOmega F 1 1 t = 2 ↔ t ≤ 1/2 := by
  by_cases h1 : t ≤ 1
  · rw [omega_one_one_flat F t ht h1]
    constructor
    · intro h
      by_contra! hh
      have he : 0 < (max (2*t-1) 0)^2/(4*t) :=
        div_pos (pow_pos (lt_of_lt_of_le (by linarith : 0 < 2*t-1) (le_max_left _ _)) 2)
          (by linarith)
      linarith
    · intro hh
      rw [max_eq_right (by linarith)]
      simp
  · rw [omega_one_one_large F t (le_of_not_ge h1)]
    have hp : 0 < t := by linarith [lt_of_not_ge h1]
    have he : 0 < 1/(4*t) := by positivity
    constructor <;> intro h <;> linarith [lt_of_not_ge h1]

/-- Equation (6) fixes the rectangular threshold used in §6.3;
this arithmetic does not assert the weighted surgery iteration. -/
theorem rectangular_alpha_eq_half (F : Type) [Field F] :
    sSup {t : ℝ | 0 ≤ t ∧ formalOmega F 1 1 t = 2} = 1/2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num,(omega_one_one_eq_two_iff F _ (by norm_num)).2 le_rfl⟩,?_⟩
  rintro t ⟨ht,h⟩
  exact (omega_one_one_eq_two_iff F t ht).1 h

theorem c5_rectangular_surgery_bound_value (F : Type) [Field F] :
    (5:ℝ)*(5-1)/(5-1+sSup {t : ℝ | 0 ≤ t ∧ formalOmega F 1 1 t = 2}) = 40/9 := by
  rw [rectangular_alpha_eq_half]
  norm_num

#print axioms rectangular_alpha_eq_half
#print axioms c5_rectangular_surgery_bound_value
end
end C5GeneralCycles
