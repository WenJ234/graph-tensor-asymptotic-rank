import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace C5CycleSurgery
open scoped BigOperators

abbrev Port (n : ℕ) := Fin n × Fin n

/-- Coordinate map in equation (12). Each compatible pair of internal
labels identifies its original coefficient uniquely. -/
def splitLocal {F : Type*} [Semiring F] {n : ℕ}
    (M : Port n → F) (A B C : Port n) : F :=
  if A.2 = B.1 ∧ B.2 = C.1 then M (A.1,C.2) else 0

def outerLocal {F : Type*} [Semiring F] {n : ℕ}
    (u v : Fin n → F) (A : Port n) : F := u A.1 * v A.2

theorem split_add {F : Type*} [Semiring F] {n : ℕ}
    (M N : Port n → F) (A B C : Port n) :
    splitLocal (M+N) A B C = splitLocal M A B C + splitLocal N A B C := by
  by_cases h : A.2 = B.1 ∧ B.2 = C.1 <;> simp [splitLocal,h]

theorem split_smul {F : Type*} [CommSemiring F] {n : ℕ}
    (s : F) (M : Port n → F) (A B C : Port n) :
    splitLocal (s • M) A B C = s * splitLocal M A B C := by
  by_cases h : A.2 = B.1 ∧ B.2 = C.1 <;> simp [splitLocal,h,smul_eq_mul]

/-- Exact n²-term split of a rank-one site, over any commutative semiring. -/
theorem split_outer {F : Type*} [CommSemiring F] {n : ℕ}
    (u v : Fin n → F) (A B C : Port n) :
    splitLocal (outerLocal u v) A B C =
      ∑ p : Fin n, ∑ q : Fin n,
        (if A.2=p then u A.1 else 0) *
        (if B=(p,q) then 1 else 0) *
        (if C.1=q then v C.2 else 0) := by
  classical
  have h (p q : Fin n) :
      (if A.2=p then u A.1 else 0) * (if B=(p,q) then 1 else 0) *
          (if C.1=q then v C.2 else 0) =
        if p=B.1 then (if q=B.2 then
          (if A.2=p then u A.1 else 0)*(if C.1=q then v C.2 else 0) else 0) else 0 := by
    by_cases hb : p=B.1 ∧ q=B.2
    · obtain ⟨rfl,rfl⟩ := hb
      simp
    · have hb' : B ≠ (p,q) := by
        intro he
        apply hb
        exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
      by_cases hp : p=B.1 <;> by_cases hq : q=B.2 <;> simp_all
  simp_rw [h, Finset.sum_ite_irrel]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases he : A.2 = B.1 ∧ B.2 = C.1
  · obtain ⟨ha,hc⟩ := he
    simp [splitLocal,outerLocal,ha,hc]
  · by_cases ha : A.2 = B.1
    · have hc : C.1 ≠ B.2 := fun hh => he ⟨ha,hh.symm⟩
      simp [splitLocal,he,hc]
    · simp [splitLocal,he,ha]

/-- Splitting the identity site produces the ordinary trace-triangle tensor. -/
theorem split_identity_cycle {F : Type*} [Semiring F] {n : ℕ}
    (A B C : Port n) :
    splitLocal (fun ij => if ij.1=ij.2 then (1:F) else 0) A B C =
      if A.2=B.1 ∧ B.2=C.1 ∧ C.2=A.1 then 1 else 0 := by
  unfold splitLocal
  by_cases ha : A.2=B.1 <;> by_cases hb : B.2=C.1 <;> by_cases hc : C.2=A.1 <;>
    simp [ha,hb,hc, (eq_comm : A.1 = C.2 ↔ C.2 = A.1)]

theorem surgery_term_count (S : ℕ → ℕ) (h₀ : S 0 = 7)
    (hs : ∀ k, S (k+1) = 4*(S k-1)+7) :
    ∀ k, S k = 2^(2*k+3)-1 := by
  intro k
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [hs,ih,show (2:ℕ)^(2*(k+1)+3)=(2:ℕ)^(2*k+3)*4 by
      rw [show 2*(k+1)+3=(2*k+3)+2 by omega,pow_add]; norm_num]
    have hp : 2 ≤ (2:ℕ)^(2*k+3) := by
      calc
        _ ≤ 2^1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    omega

#print axioms split_outer
#print axioms split_identity_cycle
#print axioms surgery_term_count
end C5CycleSurgery
