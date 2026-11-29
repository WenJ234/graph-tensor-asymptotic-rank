import C5.GeneralThinRankInduct
import C5.GeneralThinAdjacency

namespace C5GeneralCycles

def finPortValues {a b : ℕ} (u : Fin a × Fin b) : ℕ × ℕ := (u.1.val,u.2.val)

/-- Read the recursive independent port tuple, rather than the actual
graph wire tuple. The next bridge will identify the two tuples. -/
def recursiveTailValues (q r : ℕ) : (k : ℕ) → (i : Fin (2*k+2)) →
    recursiveThinTail q r k i → ℕ × ℕ
  | 0 => Fin.cases (motive := fun i => recursiveThinTail q r 0 i → ℕ × ℕ)
      finPortValues (Fin.cases finPortValues (fun j => Fin.elim0 j))
  | k+1 => Fin.cases (motive := fun i => recursiveThinTail q r (k+1) i → ℕ × ℕ)
      finPortValues (Fin.cases finPortValues (recursiveTailValues q r k))

def recursivePortValues {q r k : ℕ}
    (x : ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i) (j : ℕ) : ℕ × ℕ :=
  if h : j < 2*k+3 then
    Fin.cases (motive := fun i => ThinSourceLeg q r (recursiveThinTail q r k) i → ℕ × ℕ)
      finPortValues (recursiveTailValues q r k) ⟨j,h⟩ (x ⟨j,h⟩)
  else (0,0)

theorem recursive_port_head {q r k : ℕ}
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i) :
    recursivePortValues u 0 = finPortValues (u 0) := by
  unfold recursivePortValues
  simp only [dif_pos (by omega : 0 < 2*k+3)]
  rfl

theorem recursive_port_tail {q r k : ℕ}
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i)
    (i : Fin (2*k+2)) :
    recursivePortValues u (i.val+1) = recursiveTailValues q r k i (u i.succ) := by
  unfold recursivePortValues
  simp only [dif_pos (by have h := i.isLt; omega : i.val+1 < 2*k+3)]
  rfl

def mergeThinPoint {q r k : ℕ}
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r (k+1)) i) :
    ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i :=
  Fin.cons (α := ThinSourceLeg q r (recursiveThinTail q r k))
    ((u 0).1,(u 2).2) (fun i => u i.succ.succ.succ)

theorem recursive_port_merge {q r k : ℕ}
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r (k+1)) i)
    (j : ℕ) (hj : j < 2*k+3) :
    recursivePortValues (mergeThinPoint u) j =
      mergeFirstThree (recursivePortValues u) j := by
  cases j with
  | zero =>
    rw [recursive_port_head]
    change finPortValues ((u 0).1,(u 2).2) =
      mergeFirstThree (recursivePortValues u) 0
    have h2 := recursive_port_tail u (1 : Fin (2*(k+1)+2))
    change recursivePortValues u 2 = finPortValues (u 2) at h2
    simp [mergeFirstThree,recursive_port_head,h2,finPortValues]
  | succ j =>
    let i : Fin (2*k+2) := ⟨j,by omega⟩
    change recursivePortValues (mergeThinPoint u) (i.val+1) =
      mergeFirstThree (recursivePortValues u) (i.val+1)
    rw [recursive_port_tail,mergeFirstThree,if_neg (by omega)]
    have hplus := recursive_port_tail u i.succ.succ
    change recursivePortValues u ((i.val+1)+2) =
      recursiveTailValues q r k i (u i.succ.succ.succ) at hplus
    rw [hplus]
    rfl

#print axioms recursive_port_merge
end C5GeneralCycles

namespace C5GeneralCycles

theorem portChecks_congr (m : ℕ) (hm : 0 < m)
    {p q : ℕ → ℕ × ℕ} (h : ∀ i < m, p i = q i) :
    cyclicPortChecks m p ↔ cyclicPortChecks m q := by
  unfold cyclicPortChecks
  constructor <;> rintro ⟨hi,hw⟩
  · constructor
    · intro i hi'
      rw [← h i (by omega), ← h (i+1) hi']
      exact hi i hi'
    · rw [← h (m-1) (by omega), ← h 0 hm]
      exact hw
  · constructor
    · intro i hi'
      rw [h i (by omega), h (i+1) hi']
      exact hi i hi'
    · rw [h (m-1) (by omega),h 0 hm]
      exact hw

private theorem ports_base {q r : ℕ}
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r 0) i) :
    cyclicPortChecks 3 (recursivePortValues u) ↔
      (u 0).1=(u 2).2 ∧ (u 0).2=(u 1).1 ∧ (u 1).2=(u 2).1 := by
  have h0 := recursive_port_head u
  have h1 := recursive_port_tail u (0 : Fin 2)
  have h2 := recursive_port_tail u (1 : Fin 2)
  change recursivePortValues u 1 = finPortValues (u 1) at h1
  change recursivePortValues u 2 = finPortValues (u 2) at h2
  unfold cyclicPortChecks
  rw [show (3 : ℕ)-1 = 2 by decide,h2,h0]
  simp only [finPortValues,Fin.ext_iff]
  constructor
  · rintro ⟨h,hclose⟩
    have H0 := h 0 (by decide)
    have H1 := h 1 (by decide)
    rw [h0,h1] at H0
    rw [h1,h2] at H1
    exact ⟨hclose.symm,H0,H1⟩
  · rintro ⟨hclose,H0,H1⟩
    refine ⟨?_,hclose.symm⟩
    intro i hi
    have hb : i ≤ 1 := by omega
    interval_cases i
    · rw [h0,h1]; exact H0
    · rw [h1,h2]; exact H1

/-- Identification of recursive tensor coefficients with the natural
cycle checks. The port equivalence to the independent wire graph
class is still a separate step. -/
theorem recursive_thin_natural_checks (K : Type) [Field K] (q r k : ℕ)
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i) :
    recursiveThinCoeff K q r k u =
      (by classical exact if cyclicPortChecks (2*k+3) (recursivePortValues u) then 1 else 0) := by
  classical
  induction k with
  | zero =>
    change thinTriangle (u 0) (u 1) (u 2) = _
    unfold thinTriangle
    by_cases h : cyclicPortChecks 3 (recursivePortValues u)
    · rw [if_pos h,if_pos ((ports_base u).mp h)]
    · rw [if_neg h,if_neg (fun hp => h ((ports_base u).mpr hp))]
  | succ k ih =>
    have h0 := recursive_port_head u
    have h1 := recursive_port_tail u (0 : Fin (2*(k+1)+2))
    have h2 := recursive_port_tail u (1 : Fin (2*(k+1)+2))
    change recursivePortValues u 1 = finPortValues (u 1) at h1
    change recursivePortValues u 2 = finPortValues (u 2) at h2
    have H : cyclicPortChecks (2*(k+1)+3) (recursivePortValues u) ↔
        ((u 0).2=(u 1).1 ∧ (u 1).2=(u 2).1) ∧
        cyclicPortChecks (2*k+3) (recursivePortValues (mergeThinPoint u)) := by
      have H1 := inserted_adjacencies (2*k+3) (by omega) (recursivePortValues u)
      have hd : cyclicPortChecks (2*(k+1)+3) (recursivePortValues u) =
          cyclicPortChecks ((2*k+3)+2) (recursivePortValues u) :=
        congrArg (fun n => cyclicPortChecks n (recursivePortValues u)) (by omega)
      apply (Iff.of_eq hd).trans (H1.trans ?_)
      have he := portChecks_congr (2*k+3) (by omega) (recursive_port_merge u)
      rw [← he,h0,h1,h2]
      simp only [finPortValues,Fin.ext_iff]
    change (if (u 0).2=(u 1).1 ∧ (u 1).2=(u 2).1
      then recursiveThinCoeff K q r k (mergeThinPoint u) else 0) = _
    rw [ih]
    by_cases h : cyclicPortChecks (2*(k+1)+3) (recursivePortValues u)
    · obtain ⟨ha,hb⟩ := H.mp h
      rw [if_pos ha,if_pos hb,if_pos h]
    · rw [if_neg h]
      by_cases ha : (u 0).2=(u 1).1 ∧ (u 1).2=(u 2).1
      · rw [if_pos ha,if_neg (fun hb => h (H.mpr ⟨ha,hb⟩))]
      · rw [if_neg ha]

#print axioms recursive_thin_natural_checks
end C5GeneralCycles
