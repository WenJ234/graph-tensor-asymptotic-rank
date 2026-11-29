import C5.EuclideanCutAverages
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field

namespace C5Euclidean
open scoped BigOperators

def singleCut (k i : Fin 5) : Bool := decide (i = k)
def consecutiveCut (k i : Fin 5) : Bool := decide (i = k ∨ i = k+1)
def pentagonAdjacent (i j : Fin 5) : Prop := j=i+1 ∨ i=j+1
instance (i j : Fin 5) : Decidable (pentagonAdjacent i j) := by
  unfold pentagonAdjacent
  infer_instance

private theorem single_count (i j : Fin 5) :
    (∑ k, cross (singleCut k i) (singleCut k j)) = if i=j then 0 else 2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, singleCut, cross]

private theorem consecutive_count (i j : Fin 5) :
    (∑ k, cross (consecutiveCut k i) (consecutiveCut k j)) =
      if i=j then 0 else if pentagonAdjacent i j then 2 else 4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, consecutiveCut, pentagonAdjacent, cross]

def polygonCut (A : Fin 5 ⊕ Fin 5) (i : Fin 5) : Bool :=
  A.elim (fun k => singleCut k i) (fun k => consecutiveCut k i)

noncomputable def rawPentagonWeight (r d : ℝ) (A : Fin 5 ⊕ Fin 5) : ℝ :=
  A.elim (fun _ => (2*r-d)/2) (fun _ => (d-r)/2)

theorem rawPentagonWeight_nonneg (r d : ℝ) (h₁ : r ≤ d) (h₂ : d ≤ 2*r)
    (A : Fin 5 ⊕ Fin 5) : 0 ≤ rawPentagonWeight r d A := by
  cases A <;> simp [rawPentagonWeight] <;> linarith

theorem rawPentagonWeight_total (r d : ℝ) :
    (∑ A, rawPentagonWeight r d A) = 5*r/2 := by
  simp [Fintype.sum_sum_type,rawPentagonWeight]
  ring

theorem rawPentagonWeight_marginal (r d : ℝ) (i j : Fin 5) :
    separation (rawPentagonWeight r d) (fun A => polygonCut A i) (fun A => polygonCut A j) =
      if i=j then 0 else if pentagonAdjacent i j then r else d := by
  unfold separation
  simp only [Fintype.sum_sum_type,rawPentagonWeight,polygonCut,Sum.elim_inl,Sum.elim_inr,
    ← Finset.mul_sum,single_count,consecutive_count]
  by_cases h : i=j
  · simp [h]
  · by_cases h' : pentagonAdjacent i j <;> simp [h,h'] <;> ring

/-- An explicit normalized cut distribution for the pentagon metric with
side r and diagonal d. It proves the finite marginals independently of
how the Gaussian construction chooses its weights. -/
theorem pentagon_threshold_weights (r d : ℝ) (hr : 0 < r) (h₁ : r ≤ d) (h₂ : d ≤ 2*r) :
    ∃ w : (Fin 5 ⊕ Fin 5) → ℝ, (∀ A, 0 ≤ w A) ∧ (∑ A, w A)=1 ∧
      ∀ i j, separation w (fun A => polygonCut A i) (fun A => polygonCut A j) =
        (if i=j then 0 else if pentagonAdjacent i j then r else d)/(5*r/2) := by
  have H : 0 < 5*r/2 := by positivity
  refine ⟨fun A => rawPentagonWeight r d A/(5*r/2),
    fun A => div_nonneg (rawPentagonWeight_nonneg r d h₁ h₂ A) H.le, ?_, ?_⟩
  · rw [← Finset.sum_div,rawPentagonWeight_total,div_self H.ne']
  · intro i j
    rw [← rawPentagonWeight_marginal r d i j]
    unfold separation
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro A _
    ring

#print axioms rawPentagonWeight_marginal
#print axioms pentagon_threshold_weights
end C5Euclidean
