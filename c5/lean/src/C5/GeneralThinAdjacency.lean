import C5.HeterogeneousCycleWires

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open C5CycleSurgery WheelVerification

/-- Natural-valued ports eliminate proof-dependent equalities between Fin casts. -/
def cyclicPortChecks (m : ℕ) (p : ℕ → ℕ × ℕ) : Prop :=
  (∀ i : ℕ, i+1 < m → (p i).2 = (p (i+1)).1) ∧
    (p (m-1)).2 = (p 0).1

def mergeFirstThree (p : ℕ → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if i=0 then ((p 0).1,(p 2).2) else p (i+2)

theorem inserted_adjacencies (m : ℕ) (hm : 3 ≤ m) (p : ℕ → ℕ × ℕ) :
    cyclicPortChecks (m+2) p ↔
      ((p 0).2 = (p 1).1 ∧ (p 1).2 = (p 2).1) ∧
        cyclicPortChecks m (mergeFirstThree p) := by
  constructor
  · rintro ⟨h,hw⟩
    refine ⟨⟨h 0 (by omega),h 1 (by omega)⟩,?_,?_⟩
    · intro i hi
      have h' := h (i+2) (by omega)
      by_cases h0 : i=0
      · subst i
        simpa [mergeFirstThree] using h'
      · simpa [mergeFirstThree,h0,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'
    · have hz : m-1 ≠ 0 := by omega
      simpa [mergeFirstThree,hz,show (m-1)+2=m+2-1 by omega] using hw
  · rintro ⟨⟨h0,h1⟩,hp,hw⟩
    constructor
    · intro i hi
      rcases i with _|i
      · exact h0
      rcases i with _|i
      · exact h1
      have hi' := hp i (by omega)
      have hp1 : i+1 ≠ 0 := by omega
      by_cases hz : i=0
      · subst i
        simpa [mergeFirstThree] using hi'
      · simpa [mergeFirstThree,hz,hp1,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi'
    · have hz : m-1 ≠ 0 := by omega
      simpa [mergeFirstThree,hz,show (m-1)+2=m+2-1 by omega] using hw

theorem fin_cast_value {a b : ℕ} (h : a = b) (x : Fin a) : (Fin.cast h x).val = x.val := by
  subst b
  rfl

theorem fin_eq_iff_transport_val {M : Type*} (W : M → ℕ) {a b : M}
    (h : a=b) (x : Fin (W b)) (y : Fin (W a)) :
    x = (congrArg (fun i => Fin (W i)) h ▸ y : Fin (W b)) ↔ x.val=y.val := by
  subst b
  exact Fin.ext_iff

/-- Read the actual heterogeneous ports without the dependent bound proofs. -/
def actualPortValues {n : ℕ} (W : Fin (n+1) → ℕ)
    (x : ∀ i, HeteroPort (fun u => Fin (W u)) (finRotate _) i)
    (j : ℕ) : ℕ × ℕ :=
  if h : j < n+1 then
    ((x ⟨j,h⟩).1.val,(x ⟨j,h⟩).2.val)
  else (0,0)

theorem actual_wire_checks_iff {n : ℕ} (W : Fin (n+1) → ℕ)
    (x : ∀ i, HeteroPort (fun u => Fin (W u)) (finRotate _) i) :
    (∀ i : Fin (n+1), (x i).2.val = (x (finRotate _ i)).1.val) ↔
      cyclicPortChecks (n+1) (actualPortValues W x) := by
  have atPort (i : Fin (n+1)) : actualPortValues W x i.val = ((x i).1.val,(x i).2.val) := by
    simp only [actualPortValues,dif_pos i.isLt]
  have close : actualPortValues W x ((n+1)-1) = ((x (Fin.last n)).1.val,(x (Fin.last n)).2.val) := by
    have hidx : n+1-1 = (Fin.last n).val := by simp
    rw [hidx]
    exact atPort (Fin.last n)
  have start : actualPortValues W x 0 = ((x 0).1.val,(x 0).2.val) :=
    atPort (0 : Fin (n+1))
  constructor
  · intro h
    constructor
    · intro i hi
      let j : Fin (n+1) := ⟨i,by omega⟩
      have hj : j ≠ Fin.last n := by
        intro he
        have H := congrArg Fin.val he
        change i=n at H
        omega
      have hnext := atPort (finRotate (n+1) j)
      rw [coe_finRotate_of_ne_last hj] at hnext
      exact (congrArg Prod.snd (atPort j)).trans ((h j).trans (congrArg Prod.fst hnext).symm)
    · rw [close,start]
      have hs := h (Fin.last n)
      rw [show finRotate (n+1) (Fin.last n) = 0 from finRotate_last (n := n)] at hs
      exact hs
  · rintro ⟨h,hw⟩ i
    by_cases hi : i=Fin.last n
    · subst i
      rw [close,start] at hw
      rw [show finRotate (n+1) (Fin.last n) = 0 from finRotate_last (n := n)]
      exact hw
    · have hnext := atPort (finRotate (n+1) i)
      rw [coe_finRotate_of_ne_last hi] at hnext
      have hbefore : i.val + 1 < n+1 := by
        have H := Fin.val_lt_last hi
        omega
      have H := h i.val hbefore
      rw [atPort i,hnext] at H
      exact H

theorem hetero_cycle_coeff_natural {n : ℕ} (F : Type) [Field F]
    (W : Fin (n+1) → ℕ)
    (x : ∀ i, HeteroPort (fun u => Fin (W u)) (finRotate _) i) :
    heteroEntries (fun u => Fin (W u)) F (finRotate _) x =
      (by classical
          exact if cyclicPortChecks (n+1) (actualPortValues W x) then 1 else 0) := by
  classical
  unfold heteroEntries
  congr 1
  apply propext
  rw [← actual_wire_checks_iff]
  constructor <;> intro h i
  · exact (fin_eq_iff_transport_val W ((finRotate (n+1)).symm_apply_apply i) _ _).mp (h i)
  · exact (fin_eq_iff_transport_val W ((finRotate (n+1)).symm_apply_apply i) _ _).mpr (h i)

#print axioms hetero_cycle_coeff_natural
#print axioms inserted_adjacencies
#print axioms fin_eq_iff_transport_val
end C5GeneralCycles
