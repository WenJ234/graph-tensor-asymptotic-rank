import C5.GeneralThinAdjacency
import C5.GeneralThinRankInduct

namespace C5GeneralCycles
open C5CycleSurgery WheelVerification
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

def thinCycleWidth (q r : ℕ) {n : ℕ} (i : Fin (n+1)) : ℕ :=
  if i = Fin.last n then r else q

theorem pred_last_iff_zero {n : ℕ} (i : Fin (n+1)) :
    (finRotate (n+1)).symm i = Fin.last n ↔ i=0 := by
  constructor
  · intro h
    have H := congrArg (finRotate (n+1)) h
    simpa only [Equiv.apply_symm_apply,finRotate_last] using H
  · rintro rfl
    rw [← finRotate_last (n := n)]
    exact (finRotate (n+1)).symm_apply_apply _

theorem tail_shape (q r k : ℕ) (i : Fin (2*k+2)) :
    recursiveThinTail q r k i =
      (Fin q × Fin (if i.val=2*k+1 then r else q)) := by
  induction k with
  | zero =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst j
      rfl
  | succ k ih =>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · change (Fin q × Fin q) = (Fin q × Fin (if (0:ℕ)=2*(k+1)+1 then r else q))
      rw [if_neg (by omega)]
    · change (Fin q × Fin q) = (Fin q × Fin (if (1:ℕ)=2*(k+1)+1 then r else q))
      rw [if_neg (by omega)]
    · change recursiveThinTail q r k j = (Fin q × Fin (if j.val+2=2*(k+1)+1 then r else q))
      rw [ih j]
      have H : j.val+2=2*(k+1)+1 ↔ j.val=2*k+1 := by omega
      by_cases h : j.val=2*k+1
      · rw [if_pos h,if_pos (H.mpr h)]
      · rw [if_neg h,if_neg (fun hh => h (H.mp hh))]

/-- Both actual incident wire widths agree with the recursively ordered port. -/
theorem thin_port_type_eq (q r k : ℕ) (i : Fin (2*k+3)) :
    ThinSourceLeg q r (recursiveThinTail q r k) i =
      HeteroPort (fun e => Fin (thinCycleWidth q r e)) (finRotate _) i := by
  change ThinSourceLeg q r (recursiveThinTail q r k) i =
    (Fin (if (finRotate (2*k+3)).symm i = Fin.last (2*k+2) then r else q) ×
     Fin (if i = Fin.last (2*k+2) then r else q))
  simp only [pred_last_iff_zero]
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Fin r × Fin q) = (Fin (if (0 : Fin (2*k+3))=0 then r else q) ×
      Fin (if (0 : Fin (2*k+3)) = Fin.last (2*k+2) then r else q))
    have hl : (0 : Fin (2*k+3)) ≠ Fin.last (2*k+2) := by
      intro h
      have E := congrArg Fin.val h
      change 0 = 2*k+2 at E
      omega
    simp only [ite_true, if_neg hl]
  · change recursiveThinTail q r k j =
      (Fin (if j.succ = 0 then r else q) × Fin (if j.succ = Fin.last (2*k+2) then r else q))
    rw [tail_shape,if_neg (Fin.succ_ne_zero _)]
    have he : j.succ = Fin.last (2*k+2) ↔ j.val=2*k+1 := by
      rw [Fin.ext_iff]
      change j.val+1=2*k+2 ↔ _
      omega
    by_cases h : j.val=2*k+1
    · rw [if_pos h,if_pos (he.mpr h)]
    · rw [if_neg h,if_neg (fun hh => h (he.mp hh))]

def thinPortEquiv (q r k : ℕ) (i : Fin (2*k+3)) :
    ThinSourceLeg q r (recursiveThinTail q r k) i ≃
      HeteroPort (fun e => Fin (thinCycleWidth q r e)) (finRotate _) i :=
  Equiv.cast (thin_port_type_eq q r k i)

#print axioms thin_port_type_eq
end C5GeneralCycles
