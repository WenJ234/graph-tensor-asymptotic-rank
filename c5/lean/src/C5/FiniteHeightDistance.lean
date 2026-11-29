import C5.FiniteHeightExtension
import C5.RootedCutTelescoping

namespace C5GeneralTrees
open scoped BigOperators
noncomputable section

def heightGap {n : ℕ} (H : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  H i.succ - H i.castSucc

/-- Sum the separating-cut formula over the positive levels of the
finite chain. This includes empty chains and repeated label heights. -/
theorem finite_weighted_level_distance {n : ℕ} (H : Fin (n+1) → ℝ)
    (h : StrictMono H) (a b s : Fin (n+1)) :
    let indicator (i : Fin n) (j : Fin (n+1)) : ℝ := if H i.succ ≤ H j then 1 else 0
    (∑ i : Fin n, heightGap H i *
        (indicator i a + indicator i b - 2*indicator i s)) =
      H a + H b - 2*H s := by
  dsimp only
  let H' := extendHeight H
  let E (i : ℕ) (j : ℕ) : ℝ := if H' (i+1) ≤ H' j then 1 else 0
  let F (i : ℕ) := (H' (i+1)-H' i) * (E i a.val+E i b.val-2*E i s.val)
  have hfin :
      (∑ i : Fin n, heightGap H i *
        ((if H i.succ ≤ H a then (1:ℝ) else 0) +
          (if H i.succ ≤ H b then 1 else 0) - 2*(if H i.succ ≤ H s then 1 else 0))) =
      ∑ i : Fin n, F i.val := by
    apply Finset.sum_congr rfl
    intro i _
    have hs : H' (i.val+1) = H i.succ := extendHeight_at H i.succ
    have hi : H' i.val = H i.castSucc := extendHeight_at H i.castSucc
    simp only [F,E,heightGap,hs,hi,show H' a.val = H a from extendHeight_at H a,
      show H' b.val = H b from extendHeight_at H b,show H' s.val = H s from extendHeight_at H s]
  rw [hfin,Fin.sum_univ_eq_sum_range F]
  have Y := weighted_level_cut_sum H' n a.val b.val s.val (extendHeight_strict H h)
    (by have ha := a.isLt; omega) (by have hb := b.isLt; omega) (by have hs := s.isLt; omega)
  change (∑ i ∈ Finset.range n, F i) = (H' a.val + H' b.val - 2*H' s.val) at Y
  simpa only [show H' a.val = H a from extendHeight_at H a,
    show H' b.val = H b from extendHeight_at H b,show H' s.val = H s from extendHeight_at H s] using Y

#print axioms finite_weighted_level_distance
end
end C5GeneralTrees
