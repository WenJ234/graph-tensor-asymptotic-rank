import C5.GeneralThinValues
import C5.GeneralThinPortShape

namespace C5GeneralCycles
open C5CycleSurgery WheelVerification

private theorem finPort_cast_congr {A : Type} {a b c d : ℕ}
    (u : A) (h : A = (Fin a × Fin b)) (h' : A = (Fin c × Fin d))
    (ha : a=c) (hb : b=d) :
    finPortValues (cast h u) = finPortValues (cast h' u) := by
  subst c
  subst d
  rfl

theorem recursive_tail_values_cast (q r k : ℕ) (i : Fin (2*k+2))
    (u : recursiveThinTail q r k i) :
    recursiveTailValues q r k i u = finPortValues (cast (tail_shape q r k i) u) := by
  induction k with
  | zero =>
    revert u
    refine Fin.cases ?_ (fun j => ?_) i
    · intro u
      rfl
    · have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst j
      intro u
      rfl
  | succ k ih =>
    revert u
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · intro u
      change finPortValues (cast (rfl : recursiveThinTail q r (k+1) 0 = (Fin q × Fin q)) u) = _
      apply finPort_cast_congr _ _ _ rfl
      have H : (0 : ℕ) ≠ 2*(k+1)+1 := by omega
      change q = (if (0:ℕ)=2*(k+1)+1 then r else q)
      rw [if_neg H]
    · intro u
      change finPortValues (cast (rfl : recursiveThinTail q r (k+1) 1 = (Fin q × Fin q)) u) = _
      apply finPort_cast_congr _ _ _ rfl
      have H : (1 : ℕ) ≠ 2*(k+1)+1 := by omega
      change q = (if (1:ℕ)=2*(k+1)+1 then r else q)
      rw [if_neg H]
    · intro u
      change recursiveTailValues q r k j u = _
      rw [ih j u]
      apply finPort_cast_congr _ _ _ rfl
      have H : (j.succ.succ : Fin (2*(k+1)+2)).val=2*(k+1)+1 ↔ j.val=2*k+1 := by
        change j.val+2=2*(k+1)+1 ↔ _
        omega
      by_cases h : j.val=2*k+1
      · rw [if_pos h,if_pos (H.mpr h)]
      · rw [if_neg h,if_neg (fun hh => h (H.mp hh))]

/-- Casting along the actual incident width equations leaves both natural
wire labels unchanged. -/
theorem point_ports_match (q r k : ℕ)
    (u : ∀ i, ThinSourceLeg q r (recursiveThinTail q r k) i)
    (i : Fin (2*k+3)) :
    recursivePortValues u i.val =
      finPortValues (thinPortEquiv q r k i (u i)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change recursivePortValues u 0 = _
    rw [recursive_port_head]
    change finPortValues (cast (rfl : ThinSourceLeg q r (recursiveThinTail q r k) 0 = (Fin r × Fin q)) (u 0)) =
      finPortValues (cast (thin_port_type_eq q r k 0) (u 0))
    apply finPort_cast_congr
    · change r = thinCycleWidth q r ((finRotate (2*k+3)).symm 0)
      rw [thinCycleWidth,if_pos ((pred_last_iff_zero _).mpr rfl)]
    · change q = thinCycleWidth q r (0 : Fin (2*k+3))
      rw [thinCycleWidth,if_neg]
      intro h
      have H := congrArg Fin.val h
      change 0=2*k+2 at H
      omega
  · change recursivePortValues u (j.val+1) = _
    rw [recursive_port_tail]
    let v : recursiveThinTail q r k j := u j.succ
    change recursiveTailValues q r k j v =
      finPortValues (cast (thin_port_type_eq q r k j.succ) v)
    refine (recursive_tail_values_cast q r k j v).trans ?_
    apply finPort_cast_congr
    · change q = thinCycleWidth q r ((finRotate (2*k+3)).symm j.succ)
      rw [thinCycleWidth,if_neg (fun hh => Fin.succ_ne_zero j ((pred_last_iff_zero _).mp hh))]
    · change (if j.val=2*k+1 then r else q) = thinCycleWidth q r j.succ
      unfold thinCycleWidth
      have H : j.succ=Fin.last (2*k+2) ↔ j.val=2*k+1 := by
        rw [Fin.ext_iff]; change j.val+1=2*k+2 ↔ _; omega
      by_cases h : j.val=2*k+1
      · rw [if_pos h,if_pos (H.mpr h)]
      · rw [if_neg h,if_neg (fun hh => h (H.mp hh))]

#print axioms point_ports_match
end C5GeneralCycles
