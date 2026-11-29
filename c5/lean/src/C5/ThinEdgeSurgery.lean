import C5.GeneralSurgeryLocal
import Mathlib

namespace C5GeneralCycles
open scoped BigOperators

variable {F : Type*} [CommSemiring F]

/-- Closure of the three-vertex path by one virtual thin edge. -/
def thinTriangle {A B : Type*} [DecidableEq A] [DecidableEq B]
    (x : A × B) (y : B × B) (z : B × A) : F :=
  if x.1=z.2 ∧ x.2=y.1 ∧ y.2=z.1 then 1 else 0

/-- Split a vertex whose incoming edge is thin and outgoing edge is wide.
The two new edges are also wide. -/
def splitAtThin {A B : Type*} [DecidableEq B] (f : A × B → F)
    (x : A × B) (y z : B × B) : F :=
  if x.2=y.1 ∧ y.2=z.1 then f (x.1,z.2) else 0

/-- The actual local linear restriction is applied to the right action
of the virtual wire and uses only as many rows as the thin edge has labels. -/
def thinSurgeryMap {A B : Type*} [Fintype A]
    (f : A × B → F) (G : B × A → F) (z : B × B) : F :=
  ∑ a, f (a,z.2)*G (z.1,a)

theorem splitAtThin_action {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A × B → F) (x : A × B) (y z : B × B) :
    splitAtThin f x y z = thinSurgeryMap f (thinTriangle x y) z := by
  unfold splitAtThin thinSurgeryMap thinTriangle
  by_cases h : x.2=y.1 ∧ y.2=z.1
  · simp only [h,if_true, ← and_assoc]
    simp only [and_assoc,h,and_true,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg (fun X => h X.2),mul_zero]

theorem splitAtThin_rectangular_expansion {A B R : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] [Fintype R]
    (L : R → (A × B) → F) (M : R → (B × B) → F) (N : R → (B × A) → F)
    (h : ∀ x y z, thinTriangle x y z = ∑ r, L r x*M r y*N r z)
    (f : A × B → F) (x : A × B) (y z : B × B) :
    splitAtThin f x y z = ∑ r, L r x*M r y*thinSurgeryMap f (N r) z := by
  rw [splitAtThin_action]
  unfold thinSurgeryMap
  simp_rw [h,Finset.mul_sum,Finset.sum_comm (f:=fun a r =>
    f (a,z.2)*(L r x*M r y*N r (z.1,a)))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Number of summands after splitting: product of the numbers in the
old rank decomposition and the one rectangular triangle decomposition. -/
theorem splitAtThin_product_expansion {A B P R S : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype R] [Fintype S]
    (L : R → (A × B) → F) (M : R → (B × B) → F) (N : R → (B × A) → F)
    (h : ∀ x y z, thinTriangle x y z = ∑ r, L r x*M r y*N r z)
    (f : S → (A × B) → F) (tail : S → P → F) (p : P)
    (x : A × B) (y z : B × B) :
    splitAtThin (fun v => ∑ s, f s v*tail s p) x y z =
      ∑ sr : S × R, L sr.2 x*M sr.2 y*thinSurgeryMap (f sr.1) (N sr.2) z*tail sr.1 p := by
  have hlinear :
      splitAtThin (fun v => ∑ s, f s v*tail s p) x y z =
        ∑ s, splitAtThin (f s) x y z*tail s p := by
    unfold splitAtThin
    split <;> simp
  rw [hlinear,Fintype.sum_prod_type]
  simp_rw [splitAtThin_rectangular_expansion L M N h,Finset.sum_mul]

#print axioms splitAtThin_action
#print axioms splitAtThin_rectangular_expansion
#print axioms splitAtThin_product_expansion
end C5GeneralCycles
