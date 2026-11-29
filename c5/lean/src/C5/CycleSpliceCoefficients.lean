import C5.CycleSpliceRank
import C5.GeneralSurgeryPath

namespace C5GeneralCycles
open C5CycleSurgery
open scoped BigOperators

private theorem path_append_iff {q : ℕ} (a b : Fin q) (ys zs : List (SquarePort q)) :
    validPath a b (ys ++ zs) ↔ ∃ c, validPath a c ys ∧ validPath c b zs := by
  induction ys generalizing a with
  | nil =>
    simp only [List.nil_append, validPath]
    constructor
    · intro h
      exact ⟨a,rfl,h⟩
    · rintro ⟨_,rfl,h⟩
      exact h
  | cons y ys ih =>
    rw [List.cons_append,validPath,ih]
    constructor
    · rintro ⟨ha,c,hc,ht⟩
      exact ⟨c,⟨ha,hc⟩,ht⟩
    · rintro ⟨c,⟨ha,hc⟩,ht⟩
      exact ⟨ha,c,hc,ht⟩

private theorem path_endpoint_unique {q : ℕ} (a b c : Fin q) (ys : List (SquarePort q)) :
    validPath a b ys → validPath a c ys → b=c := by
  induction ys generalizing a with
  | nil => exact fun h h' => h.symm.trans h'
  | cons y ys ih =>
    exact fun h h' => ih y.2 h.2 h'.2

def closedPathTensorCoeff (K : Type) [Field K] (q s : ℕ)
    (u : Fin (s+1) → SquarePort q) : K :=
  closedCoeff K (u 0) (List.ofFn (fun j : Fin s => u j.succ))

/-- Joining the two genuine closed trace configurations produces one
closed larger configuration, with the new path followed by the old tail. -/
theorem splice_closed_paths (K : Type) [Field K] (q s t : ℕ)
    (u : Sum (Fin (t+1)) (Fin s) → SquarePort q) :
    spliceCoeffs (closedPathTensorCoeff K q s) (closedPathTensorCoeff K q t) u =
      closedCoeff K (u (.inl 0))
        ((List.ofFn (fun i : Fin t => u (.inl i.succ))) ++
          List.ofFn (fun i : Fin s => u (.inr i))) := by
  classical
  let p := u (.inl 0)
  let Y := List.ofFn (fun i : Fin t => u (.inl i.succ))
  let Z := List.ofFn (fun i : Fin s => u (.inr i))
  change (∑ z : Fin q, (if validPath z p.1 Z then (1:K) else 0) *
    (if validPath p.2 z Y then 1 else 0)) =
      if validPath p.2 p.1 (Y ++ Z) then 1 else 0
  by_cases h : validPath p.2 p.1 (Y ++ Z)
  · rw [if_pos h]
    obtain ⟨z,hY,hZ⟩ := (path_append_iff _ _ _ _).mp h
    rw [Finset.sum_eq_single z]
    · simp [hY,hZ]
    · intro i _ hi
      have hn : ¬ validPath p.2 i Y := fun hp => hi (path_endpoint_unique _ _ _ _ hp hY)
      simp [hn]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : validPath p.2 i Y
    · have hn : ¬ validPath i p.1 Z := fun hp => h ((path_append_iff _ _ _ _).mpr ⟨i,hi,hp⟩)
      simp [hn]
    · simp [hi]

#print axioms splice_closed_paths
end C5GeneralCycles
