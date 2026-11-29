import C5.BinarySurgeryStep
import Mathlib.Data.List.OfFn

namespace C5CycleSurgery
open scoped BigOperators

variable (F : Type*) [CommRing F]

@[reducible] def binaryPorts : ℕ → ℕ
  | 0 => 2
  | k+1 => binaryPorts k+2

@[reducible] def binaryTerms : ℕ → Type
  | 0 => Fin 6
  | k+1 => Sum (Fin 6) (binaryTerms k × (Fin 2 × Fin 2))

instance (k : ℕ) : Fintype (binaryTerms k) := by
  induction k with
  | zero => unfold binaryTerms; infer_instance
  | succ k ih => unfold binaryTerms; letI := ih; infer_instance

def binaryExpansion : (k : ℕ) →
    LeadExpansion (F:=F) (binaryTerms k) (binaryPorts k)
  | 0 => ⟨seedU F,seedV F, ![idLocal F,idLocal F],
      fun j => ![seedSecond F j,seedThird F j]⟩
  | k+1 => (binaryExpansion k).step

theorem binary_ports (k : ℕ) : binaryPorts k + 1 = 2*k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [binaryPorts]; omega

theorem binary_term_length : ∀ k, Fintype.card (binaryTerms k) + 1 = 2^(2*k+3)-1 := by
  apply surgery_term_count
  · decide
  · intro k
    change Fintype.card (Sum (Fin 6) (binaryTerms k × (Fin 2 × Fin 2))) + 1 =
      4 * (Fintype.card (binaryTerms k) + 1 - 1) + 7
    simp
    omega

private theorem rest_full {n : ℕ} (L : Fin (n+2) → BPort) :
    rest (L 0) (Fin.tail L 0) (Fin.tail (Fin.tail L)) = L := by
  unfold rest
  rw [Fin.cons_self_tail, Fin.cons_self_tail]

private theorem ofFn_rest {n : ℕ} (B C : BPort) (L : Fin n → BPort) :
    List.ofFn (rest B C L) = B :: C :: List.ofFn L := by
  simp [rest,List.ofFn_succ]

theorem binary_expansion_coeff (k : ℕ) (A : BPort) (L : Fin (binaryPorts k) → BPort) :
    (binaryExpansion F k).eval A L = closedCoeff F A (List.ofFn L) := by
  induction k generalizing A with
  | zero =>
    change Fin 2 → BPort at L
    obtain ⟨B,C,H,hL⟩ : ∃ (B C : BPort) (H : Fin 0 → BPort), rest B C H=L :=
      ⟨L 0,Fin.tail L 0,Fin.tail (Fin.tail L),rest_full L⟩
    rw [← hL,ofFn_rest,List.ofFn_zero,← split_closed_cycle]
    have hs : (fun P : BPort => closedCoeff F P []) = idLocal F := by
      funext p
      simp [closedCoeff,idLocal,validPath,eq_comm]
    rw [hs,seed_triangle]
    simp [binaryExpansion,LeadExpansion.eval,pureTail,rest,Fin.prod_univ_succ,seed_leading,mul_assoc] <;> rfl
  | succ k ih =>
    change Fin (binaryPorts k+2) → BPort at L
    obtain ⟨B,C,H,hL⟩ : ∃ (B C : BPort) (H : Fin (binaryPorts k) → BPort), rest B C H=L :=
      ⟨L 0,Fin.tail L 0,Fin.tail (Fin.tail L),rest_full L⟩
    rw [← hL,ofFn_rest, ← split_closed_cycle]
    refine (LeadExpansion.step_eval (binaryExpansion F k) A B C H).trans ?_
    congr 1
    funext p
    exact ih p H

#print axioms binary_term_length
#print axioms binary_expansion_coeff
end C5CycleSurgery
