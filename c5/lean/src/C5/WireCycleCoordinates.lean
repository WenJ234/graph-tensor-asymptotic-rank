import C5.CyclePowerCoordinates
import RawFiniteProduct
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.TensorGroupRaw

/-! Match the original coefficient tensor with its oriented binary edge product. -/
namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open GraphTensorVerification
open scoped BigOperators
noncomputable section

def endpoints (e : Fin 5) : Fin 2 → Fin 5 := ![e, successor e]
abbrev Slot (i : Fin 5) := Σ e : Fin 5, {j : Fin 2 // endpoints e j = i}

def portSlot (i : Fin 5) (b : Bool) : Slot i :=
  if b then ⟨i, ⟨0, rfl⟩⟩ else
    ⟨predecessor i, ⟨1, by simpa [endpoints] using sp i⟩⟩

def portSlotEquiv (i : Fin 5) : Bool ≃ Slot i :=
  ⟨portSlot i, fun a => decide (a.2.val = 0),
    fun b => by cases b <;> rfl, by
      rintro ⟨e,⟨j,h⟩⟩
      fin_cases j
      · have he : e = i := h
        subst i
        rfl
      · have he : successor e = i := h
        cases he
        fin_cases e <;> rfl⟩

def orientedWire (F : Type) [Field F] (e : Fin 5) : Raw (Fin 5) F :=
  (Raw.diagonal (Fin 2) F (Fin 2)).group (endpoints e)

def packing (i : Fin 5) :
    (Bool → Fin 2) ≃ ((e : Fin 5) → {j : Fin 2 // endpoints e j = i} → Fin 2) :=
  (Equiv.piCongrLeft' (fun _ : Bool => Fin 2) (portSlotEquiv i)).trans
    (Equiv.piCurry fun _ _ => Fin 2)

theorem packed_out (x : Ports (Fin 2)) (e : Fin 5) :
    packing e (x e) e ⟨0,rfl⟩ = x e true := rfl

theorem packed_in (x : Ports (Fin 2)) (e : Fin 5) :
    packing (successor e) (x (successor e)) e ⟨1,rfl⟩ = x (successor e) false := rfl

private theorem wire_entry (F : Type) [Field F]
    (x : Ports (Fin 2)) (e : Fin 5) :
    (orientedWire F e).coeff (fun i => packing i (x i) e) =
      if x e true = x (successor e) false then 1 else 0 := by
  classical
  let y (j : Fin 2) : Fin 2 := packing (endpoints e j) (x (endpoints e j)) e ⟨j,rfl⟩
  change (Raw.diagonal (Fin 2) F (Fin 2)).coeff y = _
  rw [Raw.diagonal_coeff_at (0 : Fin 2)]
  have h : (∀ j : Fin 2, y j = y 0) ↔ x e true = x (successor e) false := by
    constructor
    · intro hy
      exact (hy 1).symm
    · intro hx j
      fin_cases j
      · rfl
      · exact hx.symm
  simp only [h]

theorem concrete_equals_wire_product (F : Type) [Field F] :
    concreteCycle (Fin 2) F = ∏ e : Fin 5, ofRaw (orientedWire F e) := by
  classical
  rw [← rawIndexedProduct_fin]
  unfold concreteCycle
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent packing
  intro x
  change consistentCoeff (F := F) x =
    ∏ e : Fin 5, (orientedWire F e).coeff (fun i => packing i (x i) e)
  simp_rw [wire_entry]
  by_cases h : Consistent x
  · rw [consistentCoeff,if_pos h]
    symm
    exact Finset.prod_eq_one (fun e _ => if_pos (h e))
  · rw [consistentCoeff,if_neg h]
    unfold Consistent at h
    push_neg at h
    obtain ⟨e,he⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

#print axioms concrete_equals_wire_product
end
end C5CycleRegrouping
