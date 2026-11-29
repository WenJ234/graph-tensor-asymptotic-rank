import C5.GeneralSurgeryLocal

namespace C5CycleSurgery

variable {n : ℕ}

/-- Trace-cycle coordinate consistency, with the two boundary values exposed.
The closed cycle is obtained by joining the outgoing end to the first input. -/
def validPath (out finish : Fin n) : List (Port n) → Prop
  | [] => out = finish
  | a :: tail => out = a.1 ∧ validPath a.2 finish tail

instance (out finish : Fin n) (tail : List (Port n)) :
    Decidable (validPath out finish tail) := by
  induction tail generalizing out with
  | nil => unfold validPath; infer_instance
  | cons A tail ih => unfold validPath; letI := ih A.2; infer_instance

def closedCoeff (F : Type*) [Semiring F] (a : Port n) (tail : List (Port n)) : F :=
  if validPath a.2 a.1 tail then 1 else 0

/-- The actual coordinate equality when one site in the trace cycle becomes
three. The outside wires and all remaining site coefficients are unchanged. -/
theorem split_closed_cycle (F : Type*) [Semiring F] (A B C : Port n)
    (tail : List (Port n)) :
    splitLocal (fun P => closedCoeff F P tail) A B C =
      closedCoeff F A (B :: C :: tail) := by
  unfold splitLocal closedCoeff
  by_cases h₁ : A.2=B.1 <;> by_cases h₂ : B.2=C.1 <;>
    simp [h₁,h₂,validPath]

/-- Each new leading site in the 4-way binary split of a rank-one site is
again rank one or zero, with explicit factors, so the iteration retains only
the single identity branch. -/
theorem split_leading_factor (F : Type*) [CommSemiring F] (u : Fin n → F)
    (p : Fin n) (A : Port n) :
    (if A.2=p then u A.1 else 0) =
      outerLocal u (fun i => if i=p then 1 else 0) A := by
  by_cases h : A.2=p <;> simp [outerLocal,h]

#print axioms split_closed_cycle
#print axioms split_leading_factor
end C5CycleSurgery
