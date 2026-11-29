import C5.BinarySurgeryRank
import C5.CycleWireGeneral
import Mathlib.Logic.Equiv.Fin.Rotate

namespace C5CycleSurgery
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators
noncomputable section

private theorem ofFn_valid {n : ℕ} (out finish : Fin 2)
    (x : Fin (n+1) → BPort) :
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

private theorem rotate_entry {n : ℕ} (x : Fin (n+1) → BPort) :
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

def pairBool : (Bool → Fin 2) ≃ BPort :=
  ⟨fun p => (p false,p true),fun p b => if b then p.2 else p.1,
    fun p => by funext b; cases b <;> rfl,fun p => rfl⟩

theorem binary_surgery_wires (F : Type) [Field F] (k : ℕ) :
    ofRaw (binaryCycleRaw F k) =
      ∏ e : Fin (binaryPorts k+1),
        ofRaw (cycleWire (F:=F) (L:=Fin 2) (finRotate _) e) := by
  classical
  rw [← cycle_entries_eq_wires]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ => pairBool.symm)
  intro x
  change Fin (binaryPorts k+1) → BPort at x
  change closedCoeff F (x 0) (List.ofFn (Fin.tail x)) =
    cycleEntries (F:=F) (finRotate _) (fun i => pairBool.symm (x i))
  unfold closedCoeff cycleEntries
  have he := rotate_entry x

  let P := ∀ i : Fin (binaryPorts k+1), (x i).2 = (x (finRotate _ i)).1
  change (if validPath (x 0).2 (x 0).1 (List.ofFn (Fin.tail x)) then (1:F) else 0) =
    @ite F P (Classical.propDecidable P) 1 0
  by_cases h : validPath (x 0).2 (x 0).1 (List.ofFn (Fin.tail x))
  · have hh : P := he.mp h
    rw [if_pos h,if_pos hh]
  · have hh : ¬ P := fun h' => h (he.mpr h')
    rw [if_neg h,if_neg hh]

/-- Equation (13) for the graph tensor itself, without an assumed
coefficient-model identification. -/
theorem binary_surgery_rank_wire (F : Type) [Field F] (k : ℕ) :
    rank (∏ e : Fin (binaryPorts k+1),
      ofRaw (cycleWire (F:=F) (L:=Fin 2) (finRotate _) e)) ≤ 2^(2*k+3)-1 := by
  rw [← binary_surgery_wires]
  exact binary_surgery_rank F k

#print axioms binary_surgery_wires
#print axioms binary_surgery_rank_wire
end
end C5CycleSurgery
