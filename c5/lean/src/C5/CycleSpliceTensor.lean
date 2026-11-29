import C5.CycleSpliceCoefficients
import C5.CycleWireGeneral
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fin.Basic

namespace C5GeneralCycles
open C5CycleSurgery
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

private theorem ofFn_valid {n q : ℕ} (out finish : Fin q)
    (x : Fin (n+1) → SquarePort q) :
    validPath out finish (List.ofFn x) ↔
      out=(x 0).1 ∧ (∀ i : Fin n, (x i.castSucc).2 = (x i.succ).1) ∧
      (x (Fin.last n)).2=finish := by
  induction n generalizing out with
  | zero =>
    rw [List.ofFn_succ,List.ofFn_zero]
    simp [validPath]
  | succ n ih =>
    rw [List.ofFn_succ,validPath,ih]
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      refine ⟨fun i => ?_, h₂⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h₀
      · exact h₁ _
    · rintro ⟨hi,h₂⟩
      exact ⟨hi 0,fun j => hi j.succ,h₂⟩

private theorem rotate_entry {n q : ℕ} (x : Fin (n+1) → SquarePort q) :
    validPath (x 0).2 (x 0).1 (List.ofFn (Fin.tail x)) ↔
      ∀ i, (x i).2 = (x (finRotate (n+1) i)).1 := by
  have hx : validPath (x 0).1 (x 0).1 (List.ofFn x) ↔
      validPath (x 0).2 (x 0).1 (List.ofFn (Fin.tail x)) := by
    rw [List.ofFn_succ,validPath]
    simp
    rfl
  rw [← hx,ofFn_valid]
  simp only [true_and]
  have hn (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := by
    exact finRotate_of_lt i.isLt
  constructor
  · rintro ⟨hedge,hlast⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [finRotate_last] using hlast
    · simpa only [hn] using hedge j
  · intro h
    exact ⟨fun j => by simpa only [hn] using h j.castSucc,
      by simpa only [finRotate_last] using h (Fin.last n)⟩

def splicePairBool (q : ℕ) : (Bool → Fin q) ≃ SquarePort q :=
  ⟨fun p => (p false,p true),fun p b => if b then p.2 else p.1,
    fun p => by funext b; cases b <;> rfl,fun p => rfl⟩

/-- The square-port trace model is the actual constant-width wire cycle. -/
theorem closed_path_eq_wire_cycle (K : Type) [Field K] (q n : ℕ) :
    ofCoeffs (closedPathTensorCoeff K q n) =
      ∏ i : Fin (n+1), ofRaw (cycleWire (F:=K) (L:=Fin q) (finRotate _) i) := by
  classical
  rw [← cycle_entries_eq_wires]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ => (splicePairBool q).symm)
  intro u
  change closedPathTensorCoeff K q n u =
    cycleEntries (F:=K) (finRotate _) (fun i => (splicePairBool q).symm (u i))
  have E := rotate_entry u
  change (if validPath (u 0).2 (u 0).1 (List.ofFn (Fin.tail u)) then (1:K) else 0) =
    @ite K (∀ i : Fin (n+1), (u i).2=(u (finRotate _ i)).1) (Classical.propDecidable _) 1 0
  by_cases h : validPath (u 0).2 (u 0).1 (List.ofFn (Fin.tail u))
  · rw [if_pos h,if_pos (E.mp h)]
  · rw [if_neg h,if_neg (fun H => h (E.mpr H))]

private theorem rank_reindexed_sites {I J C K : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [Fintype C] [Field K]
    (e : I ≃ J) (T : (I → C) → K) :
    rank (ofCoeffs (fun u : J → C => T (u ∘ e))) ≤ rank (ofCoeffs T) := by
  classical
  obtain ⟨w,f,h⟩ := (GraphTensorVerification.rankLE_iff_restrict_diag T
    (rank (ofCoeffs T))).mpr (SiteTensor.le_rank _)
  apply rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
  refine ⟨w,fun j i => f j (e.symm i),?_⟩
  funext x
  rw [congrFun h (x ∘ e)]
  change (∑ j, w j * ∏ i, f j i (x (e i))) =
    ∑ j, w j * ∏ i, f j (e.symm i) (x i)
  apply Finset.sum_congr rfl
  intro j _
  let F (i : J) : K := f j (e.symm i) (x i)
  have H : (∏ i, f j i (x (e i))) = ∏ i, F (e i) := by
    apply Finset.prod_congr rfl
    intro i _
    change f j i (x (e i)) = f j (e.symm (e i)) (x (e i))
    exact congrArg (fun a : I => f j a (x (e i))) (e.symm_apply_apply i).symm
  exact congrArg (w j * ·) (H.trans (e.prod_comp F))

private def spliceOrder (s t : ℕ) : Sum (Fin (t+1)) (Fin s) ≃ Fin (t+s+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem spliceOrder_left (s t : ℕ) (i : Fin (t+1)) :
    (spliceOrder s t (.inl i)).val = i.val := rfl

private theorem spliceOrder_right (s t : ℕ) (i : Fin s) :
    (spliceOrder s t (.inr i)).val = t+1+i.val := rfl

private theorem splice_order_coeff (K : Type) [Field K] (q s t : ℕ)
    (u : Fin (t+s+1) → SquarePort q) :
    spliceCoeffs (closedPathTensorCoeff K q s) (closedPathTensorCoeff K q t)
      (u ∘ spliceOrder s t) =
      closedPathTensorCoeff K q (t+s) u := by
  rw [splice_closed_paths]
  unfold closedPathTensorCoeff
  rw [List.ofFn_add]
  have L :
      (List.ofFn fun i : Fin t => (u ∘ spliceOrder s t) (Sum.inl i.succ)) =
      (List.ofFn fun i : Fin t => u (Fin.castLE (by omega : t ≤ t+s) i).succ) := by
    apply congrArg List.ofFn
    funext i
    apply congrArg u
    exact Fin.ext (spliceOrder_left s t i.succ)
  have R :
      (List.ofFn fun i : Fin s => (u ∘ spliceOrder s t) (Sum.inr i)) =
      (List.ofFn fun i : Fin s => u (Fin.natAdd t i).succ) := by
    apply congrArg List.ofFn
    funext i
    apply congrArg u
    apply Fin.ext
    rw [spliceOrder_right]
    change t+1+i.val=t+i.val+1
    omega
  rw [L,R]
  have h : (u ∘ spliceOrder s t) (Sum.inl 0) = u 0 :=
    congrArg u (Fin.ext (spliceOrder_left s t 0))
  rw [h]

/-- At any width, the rank of the joined real graph tensor is bounded by
the product of the ranks of its two input cycles. -/
theorem closed_path_compose_rank (K : Type) [Field K] (q s t : ℕ) :
    rank (ofCoeffs (closedPathTensorCoeff K q (t+s))) ≤
      rank (ofCoeffs (closedPathTensorCoeff K q s)) *
      rank (ofCoeffs (closedPathTensorCoeff K q t)) := by
  have H := rank_reindexed_sites (spliceOrder s t)
    (spliceCoeffs (closedPathTensorCoeff K q s) (closedPathTensorCoeff K q t))
  rw [show (fun u => spliceCoeffs (closedPathTensorCoeff K q s) (closedPathTensorCoeff K q t)
    (u ∘ spliceOrder s t)) = closedPathTensorCoeff K q (t+s) from
    funext (splice_order_coeff K q s t)] at H
  exact H.trans (rank_splice_coeff_le _ _)

#print axioms closed_path_eq_wire_cycle
#print axioms closed_path_compose_rank
end
end C5GeneralCycles
