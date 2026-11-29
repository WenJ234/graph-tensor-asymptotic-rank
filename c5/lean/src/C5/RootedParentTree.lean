import Mathlib

namespace C5GeneralTrees
open SimpleGraph

variable {V : Type*} [Fintype V]

def parentGraph (root : V) (p : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => u ≠ root ∧ p u = v)

/-- One parent at a lower height for every non-root vertex gives an
actual tree. The only use of finiteness is the exact graph edge count. -/
theorem parentGraph_isTree (root : V) (p : V → V) (height : V → ℕ)
    (h : ∀ v, v ≠ root → height (p v) < height v) :
    (parentGraph root p).IsTree := by
  classical
  let G := parentGraph root p
  have adjParent (x : V) (hx : x ≠ root) : G.Adj x (p x) := by
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨fun e => ?_,Or.inl ⟨hx,rfl⟩⟩
    exact (h x hx).ne (congrArg height e).symm
  have connectedToRoot (x : V) : G.Reachable x root := by
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases e : x = root
      · subst x; exact .rfl
      · exact (adjParent x e).reachable.trans (ih (p x) (h x e))
  letI : Nonempty V := ⟨root⟩
  have hconn : G.Connected := ⟨fun u v => (connectedToRoot u).trans (connectedToRoot v).symm⟩
  let E (v : {v : V // v ≠ root}) : G.edgeSet :=
    ⟨s(v.val,p v.val), G.mem_edgeSet.mpr (adjParent v.val v.property)⟩
  have hi : Function.Injective E := by
    intro a b e
    have he := congrArg (fun c : G.edgeSet => c.val) e
    rcases Sym2.eq_iff.mp he with ⟨e₁,_⟩|⟨e₁,e₂⟩
    · exact Subtype.ext e₁
    · have h₁ := h a.val a.property
      have h₂ := h b.val b.property
      rw [← e₁] at h₂
      rw [e₂] at h₁
      exact (h₁.asymm h₂).elim
  have hs : Function.Surjective E := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hab).2 with ⟨ha,hp⟩|⟨hb,hp⟩
      · exact ⟨⟨a,ha⟩,Subtype.ext (by change s(a,p a)=s(a,b); rw [hp])⟩
      · exact ⟨⟨b,hb⟩,Subtype.ext (by change s(b,p b)=s(a,b); rw [hp,Sym2.eq_swap])⟩
  let e := Equiv.ofBijective E ⟨hi,hs⟩
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn,?_⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hh : (Finset.univ.filter (fun a : V => a ≠ root)) = Finset.univ.erase root := by
    ext x; simp
  rw [hh,Finset.card_erase_of_mem (Finset.mem_univ root),Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

#print axioms parentGraph_isTree
end C5GeneralTrees
