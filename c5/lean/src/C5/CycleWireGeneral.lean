import C5.WireCycleCoordinates

namespace C5CycleSurgery
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open GraphTensorVerification
open scoped BigOperators
noncomputable section

variable {I L F : Type} [Fintype I] [Nonempty I] [Fintype L] [Field F]

def ends (next : I ≃ I) (e : I) : Fin 2 → I := ![e,next e]

abbrev SiteSlot (next : I ≃ I) (i : I) :=
  Σ e : I, {j : Fin 2 // ends next e j = i}

def cycleSlot (next : I ≃ I) (i : I) (b : Bool) : SiteSlot next i :=
  if b then ⟨i,⟨0,rfl⟩⟩ else ⟨next.symm i,⟨1,by simpa [ends]⟩⟩

def cycleSlotEquiv (next : I ≃ I) (i : I) : Bool ≃ SiteSlot next i :=
  ⟨cycleSlot next i,fun a => decide (a.2.val=0),fun b => by cases b <;> rfl,
    by
      rintro ⟨e,⟨j,h⟩⟩
      fin_cases j
      · have he : e=i := h
        subst i
        rfl
      · have he : next e=i := h
        subst i
        change cycleSlot next (next e) false = _
        simp only [cycleSlot,Bool.false_eq_true,if_false]
        refine Sigma.ext (next.symm_apply_apply e) ?_
        apply (Subtype.heq_iff_coe_eq ?_).2
        · rfl
        · intro j
          change ends next (next.symm (next e)) j = next e ↔ ends next e j = next e
          rw [next.symm_apply_apply]⟩

def wirePacking (next : I ≃ I) (i : I) :
    (Bool → L) ≃ ((e : I) → {j : Fin 2 // ends next e j = i} → L) :=
  (Equiv.piCongrLeft' (fun _ : Bool => L) (cycleSlotEquiv next i)).trans
    (Equiv.piCurry fun _ _ => L)

def cycleWire (next : I ≃ I) (e : I) : Raw I F :=
  (Raw.diagonal (Fin 2) F L).group (ends next e)

def cycleEntries (next : I ≃ I) (x : I → Bool → L) : F :=
  @ite F (∀ i, x i true = x (next i) false) (Classical.propDecidable _) 1 0

private theorem cycle_wire_entry (next : I ≃ I) (x : I → Bool → L) (e : I) :
    (cycleWire (F:=F) (L:=L) next e).coeff (fun i => wirePacking next i (x i) e) =
      @ite F (x e true = x (next e) false) (Classical.propDecidable _) 1 0 := by
  classical
  let y (j : Fin 2) : L := wirePacking next (ends next e j) (x (ends next e j)) e ⟨j,rfl⟩
  change (Raw.diagonal (Fin 2) F L).coeff y = _
  rw [Raw.diagonal_coeff_at (0 : Fin 2)]
  have h : (∀ j : Fin 2, y j = y 0) ↔ x e true = x (next e) false := by
    constructor
    · intro h
      exact (h 1).symm
    · intro h j
      fin_cases j
      · rfl
      · exact h.symm
  simp only [h]

theorem cycle_entries_eq_wires (next : I ≃ I) :
    ofCoeffs (cycleEntries (F:=F) (L:=L) next) = ∏ e : I, ofRaw (cycleWire (L:=L) next e) := by
  classical
  rw [← rawIndexedProduct_class]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (wirePacking next)
  intro x
  change cycleEntries (F:=F) next x =
    ∏ e : I, (cycleWire (F:=F) (L:=L) next e).coeff (fun i => wirePacking next i (x i) e)
  simp_rw [cycle_wire_entry]
  by_cases h : ∀ i, x i true = x (next i) false
  · unfold cycleEntries
    rw [if_pos h]
    exact (Finset.prod_eq_one (fun i _ => if_pos (h i))).symm
  · unfold cycleEntries
    rw [if_neg h]
    push_neg at h
    obtain ⟨e,he⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)).symm

#print axioms cycle_entries_eq_wires
end
end C5CycleSurgery
