import C5.TreeCycleCut

namespace C5GeneralTrees
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Turning the three nonempty branches of a centroid into the probability
measure used in Theorem 5.1. -/
theorem centroid_branch_distribution (b : V → Fin 3) (k : ℝ)
    (hcard : (Fintype.card V : ℝ) = 2*k+1)
    (hbranch : ∀ j : Fin 3, 1 ≤ (Fintype.card {u // b u = j} : ℝ)) :
    ∃ p : V → ℝ, (∀ u, 0 ≤ p u) ∧ (∑ u, p u) = 1 ∧
      ∀ u, p u = mass k (Fintype.card {v // b v = b u}) /
                           (Fintype.card {v // b v = b u} : ℝ) := by
  classical
  let H (j : Fin 3) : ℝ := Fintype.card {u // b u = j}
  let p (u : V) := mass k (H (b u)) / H (b u)
  have hH : ∀ j, 1 ≤ H j := hbranch
  have hs : (∑ j, H j) = 2*k+1 := by
    simpa only [H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,hcard]
      using Fintype.sum_fiberwise' b (fun _ : Fin 3 => (1 : ℝ))
  have hk : 1 ≤ k := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => hH j)
    norm_num at h
    linarith
  have hden : 0 < 4*k-1 := by linarith
  have hp (u : V) : 0 ≤ p u := by
    dsimp only [p,mass]
    exact div_nonneg (div_nonneg (by linarith [hH (b u)]) hden.le) (by linarith [hH (b u)])
  refine ⟨p,hp,?_,fun u => rfl⟩
  have hf := Fintype.sum_fiberwise' b (fun j => mass k (H j) / H j)
  change _ = ∑ u, p u at hf
  rw [← hf]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hr (j : Fin 3) : H j * (mass k (H j) / H j) = mass k (H j) := by
    field_simp [show H j ≠ 0 by linarith [hH j]]
  change (∑ j, H j * (mass k (H j) / H j)) = 1
  simp_rw [hr,mass]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,hs]
  have hthree : (∑ _ : Fin 3, (1 : ℝ)) = 3 := by norm_num
  rw [hthree]
  apply (div_eq_iff (ne_of_gt hden)).2
  ring


/-- For the transformed labelled tree, the proof needs only the three root
branch membership map and containment of each descendant side in one branch. -/
theorem tree_cycle_centroid_upper (S : E → V → Bool) (w : E → ℝ)
    (next : V ≃ V) (k : ℝ) (b : V → Fin 3)
    (hk : 1 ≤ k) (hcard : (Fintype.card V : ℝ) = 2*k+1)
    (hbranch : ∀ j : Fin 3, 1 ≤ (Fintype.card {u // b u = j} : ℝ))
    (hsmall : ∀ j : Fin 3, (Fintype.card {u // b u = j} : ℝ) ≤ k)
    (hw : ∀ e, 0 ≤ w e)
    (hcopo : ∀ p : V → ℝ, (∀ u, 0 ≤ p u) → (∑ u,p u)=1 →
      2 * (∑ u, ∑ v, p u * p v * treeCutDistance S w u v) ≤ 1)
    (hdesc : ∀ e, ∃ j : Fin 3, ∀ u, S e u = true → b u = j) :
    (∑ u, treeCutDistance S w u (next u)) ≤ value k := by
  classical
  obtain ⟨p,hp,hnorm,hpeq⟩ := centroid_branch_distribution b k hcard hbranch
  refine centroid_uniform_bound S w p next k hnorm hw (hcopo p hp hnorm) (fun e => ?_) hk
  by_cases hh : ∀ u, S e u = false
  · exact Or.inl hh
  · obtain ⟨j,hj⟩ := hdesc e
    have hep : ∃ u, S e u = true := by
      push_neg at hh
      obtain ⟨u,hu⟩ := hh
      refine ⟨u,?_⟩
      cases h : S e u <;> simp_all
    obtain ⟨x,hx⟩ := hep
    let H : ℝ := Fintype.card {u // b u = j}
    have hsum : (∑ u, if S e u then (1 : ℝ) else 0) =
        (Fintype.card {u // S e u = true} : ℝ) := by
      rw [Fintype.card_subtype, ← Finset.sum_filter]
      simp
    let f : {u // S e u = true} → {u // b u = j} := fun u => ⟨u.1,hj u.1 u.2⟩
    have hf : Function.Injective f := fun u v hv => Subtype.ext (congrArg (fun z : {u // b u = j} => z.val) hv)
    have hpos : 0 < Fintype.card {u // S e u = true} :=
      Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    refine Or.inr ⟨H, ?_, ?_, hsmall j, ?_⟩
    · rw [hsum]
      exact_mod_cast (show 1 ≤ Fintype.card {u // S e u = true} from hpos)
    · rw [hsum]
      dsimp [H]
      exact_mod_cast Fintype.card_le_of_injective f hf
    · intro u hu
      rw [hpeq, hj u hu]

#print axioms centroid_branch_distribution
#print axioms tree_cycle_centroid_upper
end
end C5GeneralTrees
