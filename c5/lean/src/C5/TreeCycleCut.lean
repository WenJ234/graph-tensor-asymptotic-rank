import C5.TreeCutSum

namespace C5GeneralTrees
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Each cycle label accounts for at most two crossing edges of a cut. The
successor permutation also covers arbitrary cyclic labelings. -/
theorem cycle_crossing_bound (next : V ≃ V) (S : V → Bool) :
    (∑ u, if S u ≠ S (next u) then (1 : ℝ) else 0) ≤
    2 * (∑ u, if S u then (1 : ℝ) else 0) := by
  have h (u : V) :
      (if S u ≠ S (next u) then (1 : ℝ) else 0) ≤
        (if S u then (1 : ℝ) else 0) + (if S (next u) then (1 : ℝ) else 0) := by
    cases h₁ : S u <;> cases h₂ : S (next u) <;> simp [h₁,h₂]
  have he := Equiv.sum_comp next (fun u : V => if S u then (1 : ℝ) else 0)
  calc
    _ ≤ ∑ u, ((if S u then (1 : ℝ) else 0) +
        (if S (next u) then (1 : ℝ) else 0)) := Finset.sum_le_sum (fun u _ => h u)
    _ = _ := by rw [Finset.sum_add_distrib,he,two_mul]

/-- Proof of the upper bound for a centroided tree's cut representation; each
descendant cut is confined to a root branch, with its mass inherited uniformly
from that branch. A zero-label cut is handled without division by its size. -/
theorem centroid_uniform_bound (S : E → V → Bool) (w : E → ℝ) (p : V → ℝ)
    (next : V ≃ V) (k : ℝ)
    (hnorm : ∑ v, p v = 1) (hw : ∀ e, 0 ≤ w e)
    (hpc : 2 * (∑ u, ∑ v, p u * p v * treeCutDistance S w u v) ≤ 1)
    (hdesc : ∀ e, (∀ u, S e u = false) ∨
      ∃ H : ℝ, 1 ≤ (∑ u, if S e u then (1 : ℝ) else 0) ∧
        (∑ u, if S e u then (1 : ℝ) else 0) ≤ H ∧ H ≤ k ∧
        (∀ u, S e u = true → p u = mass k H / H))
    (hk : 1 ≤ k) :
    (∑ u, treeCutDistance S w u (next u)) ≤ value k := by
  refine centroid_cut_bound S w p next k hnorm hw hpc (fun e => ?_) hk
  rcases hdesc e with hs | ⟨H,h₁,h₂,h₃,hu⟩
  · simp [hs]
  · let h := ∑ u, if S e u then (1 : ℝ) else 0
    have hemp : (∑ u, if S e u then p u else 0) = h * mass k H / H := by
      have hp (u : V) :
          (if S e u then p u else 0) =
          (if S e u then (1 : ℝ) else 0) * (mass k H / H) := by
        cases hh : S e u
        · simp [hh]
        · simp [hh, hu u hh]
      simp_rw [hp, ← Finset.sum_mul]
      exact (mul_div_assoc h (mass k H) H).symm
    rw [hemp]
    calc
      _ ≤ 2*h := cycle_crossing_bound next (S e)
      _ ≤ _ := descendant_mass_bound h₁ h₂ h₃

#print axioms cycle_crossing_bound
#print axioms centroid_uniform_bound
end
end C5GeneralTrees
