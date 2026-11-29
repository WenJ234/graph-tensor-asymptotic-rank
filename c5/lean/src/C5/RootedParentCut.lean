import C5.RootedParentTree

namespace C5GeneralTrees
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- A predicate constant across every parent edge except one describes
exactly the root-side complement of deleting that exceptional edge. -/
theorem parent_edge_deleted_cut (root : V) (p : V → V) (height : V → ℕ)
    (h : ∀ v, v ≠ root → height (p v) < height v)
    (c : V) (hc : c ≠ root) (D : V → Prop)
    (hr : ¬ D root) (hd : D c)
    (hs : ∀ v, v ≠ root → v ≠ c → (D v ↔ D (p v))) (v : V) :
    ¬ (parentGraph root p |>.deleteEdges {s(c,p c)}).Reachable root v ↔ D v := by
  classical
  let G := parentGraph root p
  let H := G.deleteEdges {s(c,p c)}
  have hp (u : V) (hu : u ≠ root) (hu' : u ≠ c) : H.Adj u (p u) := by
    apply deleteEdges_adj.mpr
    constructor
    · exact (fromRel_adj _ _ _).mpr ⟨fun e => (h u hu).ne (congrArg height e).symm,
        Or.inl ⟨hu,rfl⟩⟩
    · simp only [Set.mem_singleton_iff]
      intro e
      rcases Sym2.eq_iff.mp e with ⟨e',_⟩ | ⟨e',e''⟩
      · exact hu' e'
      · have h₁ := h u hu
        rw [e'',e'] at h₁
        exact (h c hc).asymm h₁
  have permanent {u w : V} (he : H.Adj u w) : D u ↔ D w := by
    obtain ⟨had,he'⟩ := deleteEdges_adj.mp he
    rcases ((fromRel_adj _ _ _).mp had).2 with ⟨hu,rfl⟩|⟨hw,e⟩
    · apply hs u hu
      intro eu
      apply he'
      simp [eu]
    · subst u
      symm
      apply hs w hw
      intro ew
      apply he'
      simp [ew,Sym2.eq_swap]
  have walkPermanent {u w : V} (q : H.Walk u w) : D u ↔ D w := by
    induction q with
    | nil => rfl
    | cons e _ ih => exact (permanent e).trans ih
  have reachable_of_outside (w : V) : ¬ D w → H.Reachable w root := by
    induction w using (measure height).wf.induction with
    | h w ih =>
      intro hD
      by_cases e : w=root
      · subst w; exact .rfl
      · have wc : w ≠ c := fun r => hD (r.symm ▸ hd)
        exact (hp w e wc).reachable.trans (ih (p w) (h w e) (fun hh => hD ((hs w e wc).mpr hh)))
  constructor
  · intro hh
    by_contra hv
    exact hh (reachable_of_outside v hv).symm
  · rintro hv ⟨q⟩
    exact hr ((walkPermanent q).mpr hv)

#print axioms parent_edge_deleted_cut
end C5GeneralTrees
