import C5.CycleWireGeneral
import RawFiniteProduct
import WireDimension

namespace C5CycleSurgery
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification GraphTensorVerification
open scoped BigOperators
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]
variable (L : I → Type) [∀ i, Fintype (L i)]

/-- The two factors of a vertex leg may have different dimensions. -/
def HeteroPort (next : I ≃ I) (i : I) : Type :=
  L (next.symm i) × L i

instance heteroPortFintype (next : I ≃ I) (i : I) : Fintype (HeteroPort L next i) :=
  inferInstanceAs (Fintype (L (next.symm i) × L i))

private def boolEquiv (next : I ≃ I) (i : I) :
    HeteroPort L next i ≃ (∀ b : Bool, L ((cycleSlot next i b).1)) where
  toFun x b := match b with | false => x.1 | true => x.2
  invFun f := (f false,f true)
  left_inv x := rfl
  right_inv f := by funext b; cases b <;> rfl

def heteroPack (next : I ≃ I) (i : I) :
    HeteroPort L next i ≃ ((e : I) → {j : Fin 2 // ends next e j = i} → L e) :=
  (boolEquiv L next i).trans
    (((Equiv.piCongrLeft' (fun s : SiteSlot next i => L s.1) (cycleSlotEquiv next i).symm)).symm.trans
      (Equiv.piCurry fun e _ => L e))

private theorem packed_at_slot (next : I ≃ I) (i : I) (x : HeteroPort L next i) (b : Bool) :
    heteroPack L next i x (cycleSlot next i b).1 (cycleSlot next i b).2 =
      boolEquiv L next i x b := by
  let E := Equiv.piCongrLeft' (fun s : SiteSlot next i => L s.1)
    (cycleSlotEquiv next i).symm
  exact congrFun (E.apply_symm_apply (boolEquiv L next i x)) b

def heteroWire (F : Type) [Field F] (next : I ≃ I) (e : I) : Raw I F :=
  (Raw.diagonal (Fin 2) F (L e)).group (ends next e)

def heteroEntries (F : Type) [Field F] (next : I ≃ I)
    (x : ∀ i, HeteroPort L next i) : F := by
  classical
  exact if ∀ e : I, (x e).2 = (congrArg L (next.symm_apply_apply e) ▸ (x (next e)).1 : L e)
    then 1 else 0

private theorem transport_apply {A : Type} (D : A → Type) (f : ∀ a, D a)
    {a b : A} (e : a=b) : (e ▸ f a : D b) = f b := by
  subst b
  rfl

private theorem transport_slot {A : Type} {P : A → Type} (L : A → Type)
    (f : (a : Sigma P) → L a.1) {a b : Sigma P} (e : a=b) :
    (congrArg L (congrArg Sigma.fst e) ▸ f a : L b.1) = f b := by
  subst b
  rfl

theorem hetero_entries_eq_wires (F : Type) [Field F] (next : I ≃ I) :
    ofCoeffs (heteroEntries L F next) = ∏ e : I, ofRaw (heteroWire L F next e) := by
  classical
  rw [← rawIndexedProduct_class]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (heteroPack L next)
  intro x
  change heteroEntries L F next x =
    ∏ e : I, (heteroWire L F next e).coeff (fun i => heteroPack L next i (x i) e)
  have hwire (e : I) :
      (heteroWire L F next e).coeff (fun i => heteroPack L next i (x i) e) =
      if (x e).2 = (congrArg L (next.symm_apply_apply e) ▸ (x (next e)).1 : L e)
        then 1 else 0 := by
    let y (j : Fin 2) : L e :=
      heteroPack L next (ends next e j) (x (ends next e j)) e ⟨j,rfl⟩
    change (Raw.diagonal (Fin 2) F (L e)).coeff y = _
    rw [Raw.diagonal_coeff_at (0 : Fin 2)]
    have h0 : y 0 = (x e).2 := packed_at_slot L next e (x e) true
    have h1 : y 1 = (congrArg L (next.symm_apply_apply e) ▸ (x (next e)).1 : L e) := by
      have H := packed_at_slot L next (next e) (x (next e)) false
      have hh : (cycleSlot next (next e) false : SiteSlot next (next e)) = ⟨e,⟨1,rfl⟩⟩ := by
        simp only [cycleSlot,Bool.false_eq_true,if_false]
        refine Sigma.ext (next.symm_apply_apply e) ?_
        apply (Subtype.heq_iff_coe_eq ?_).2
        · rfl
        · intro j
          change ends next (next.symm (next e)) j = next e ↔ ends next e j = next e
          rw [next.symm_apply_apply]
      have G := congrArg (fun s : SiteSlot next (next e) => s.1) hh
      have H' : (congrArg L G ▸ (heteroPack L next (next e) (x (next e))
          (cycleSlot next (next e) false).1 (cycleSlot next (next e) false).2) : L e) =
          heteroPack L next (next e) (x (next e)) e ⟨1,rfl⟩ := by
        let Hfun (s : SiteSlot next (next e)) : L s.1 :=
          heteroPack L next (next e) (x (next e)) s.1 s.2
        exact transport_slot L Hfun hh
      change _ = (x (next e)).1 at H
      rw [H] at H'
      exact H'.symm
    have he : (∀ j : Fin 2, y j = y 0) ↔
        (x e).2 = (congrArg L (next.symm_apply_apply e) ▸ (x (next e)).1 : L e) := by
      rw [← h0, ← h1, eq_comm]
      constructor
      · intro h; exact h 1
      · intro h j; fin_cases j <;> first | rfl | exact h
    simp only [he]
  simp_rw [hwire]
  unfold heteroEntries
  split
  · rename_i h
    exact (Finset.prod_eq_one (fun i _ => if_pos (h i))).symm
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

#print axioms hetero_entries_eq_wires
end
end C5CycleSurgery
