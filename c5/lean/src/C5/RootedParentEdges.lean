import C5.RootedParentTree

namespace C5GeneralTrees
open SimpleGraph
noncomputable section
variable {V : Type*}

def parentEdge (root : V) (p : V → V) (height : V → ℕ)
    (h : ∀ v, v ≠ root → height (p v) < height v)
    (v : {v : V // v ≠ root}) : (parentGraph root p).edgeSet :=
  ⟨s(v.val,p v.val), (parentGraph root p).mem_edgeSet.mpr
    ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => (h v.val v.property).ne (congrArg height e).symm,
       Or.inl ⟨v.property,rfl⟩⟩)⟩

/-- Every actual tree edge is indexed by its unique non-root child. -/
def parentEdgeEquiv (root : V) (p : V → V) (height : V → ℕ)
    (h : ∀ v, v ≠ root → height (p v) < height v) :
    {v : V // v ≠ root} ≃ (parentGraph root p).edgeSet := by
  classical
  let E := parentEdge root p height h
  have hi : Function.Injective E := by
    intro a b e
    have he : s(a.val,p a.val) = s(b.val,p b.val) := congrArg Subtype.val e
    rcases Sym2.eq_iff.mp he with ⟨e₁,_⟩|⟨e₁,e₂⟩
    · exact Subtype.ext e₁
    · have h₁ := h a.val a.property
      have h₂ := h b.val b.property
      rw [← e₁] at h₂
      rw [e₂] at h₁
      exact (h₁.asymm h₂).elim
  have hs : Function.Surjective E := by
    let G := parentGraph root p
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hab).2 with ⟨ha,hp⟩|⟨hb,hp⟩
      · exact ⟨⟨a,ha⟩,Subtype.ext (by change s(a,p a)=s(a,b); rw [hp])⟩
      · exact ⟨⟨b,hb⟩,Subtype.ext (by change s(b,p b)=s(a,b); rw [hp,Sym2.eq_swap])⟩
  exact Equiv.ofBijective E ⟨hi,hs⟩

theorem parentEdgeEquiv_apply_val (root : V) (p : V → V) (height : V → ℕ)
    (h : ∀ v, v ≠ root → height (p v) < height v) (v : {v : V // v ≠ root}) :
    (parentEdgeEquiv root p height h v).val = s(v.val,p v.val) := rfl

#print axioms parentEdgeEquiv_apply_val
end
end C5GeneralTrees
