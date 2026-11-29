import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Simultaneous nonvanishing of finitely many bilinear forms on a rank-one
matrix in the affine chart (1,s) (1,t)ᵀ. -/
namespace C5Shitov
variable {F A : Type*} [Field F] [Infinite F] [Fintype A]

theorem linear_finite_avoid (a b : A → F) (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ x : F, ∀ i, a i + b i*x ≠ 0 := by
  classical
  let bad : Finset F := Finset.univ.image (fun i => -a i / b i)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset bad
  refine ⟨x, fun i hi => ?_⟩
  by_cases hb : b i = 0
  · simp [hb] at hi
    exact (h i).elim (fun ha => ha hi) (fun hr => hr hb)
  · have hx' : x = -a i / b i := by
      apply (eq_div_iff hb).mpr
      linear_combination hi
    exact hx (by rw [hx']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem bilinear_finite_avoid (a b c d : A → F)
    (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0 ∨ d i ≠ 0) :
    ∃ s t : F, ∀ i, (a i + b i*s) + (c i + d i*s)*t ≠ 0 := by
  classical
  let e i := if a i ≠ 0 ∨ b i ≠ 0 then a i else c i
  let f i := if a i ≠ 0 ∨ b i ≠ 0 then b i else d i
  have hef (i) : e i ≠ 0 ∨ f i ≠ 0 := by
    by_cases hi : a i ≠ 0 ∨ b i ≠ 0
    · simpa [e,f,hi] using hi
    · have hh : c i ≠ 0 ∨ d i ≠ 0 := by
        rcases h i with ha | hb | hc | hd
        · exact (hi (Or.inl ha)).elim
        · exact (hi (Or.inr hb)).elim
        · exact Or.inl hc
        · exact Or.inr hd
      simpa [e,f,hi] using hh
  obtain ⟨s,hs⟩ := linear_finite_avoid e f hef
  have hst (i) : a i + b i*s ≠ 0 ∨ c i + d i*s ≠ 0 := by
    by_cases hi : a i ≠ 0 ∨ b i ≠ 0
    · exact Or.inl (by simpa [e,f,hi] using hs i)
    · exact Or.inr (by simpa [e,f,hi] using hs i)
  obtain ⟨t,ht⟩ := linear_finite_avoid (fun i => a i + b i*s) (fun i => c i+d i*s) hst
  exact ⟨s,t,ht⟩

#print axioms bilinear_finite_avoid
end C5Shitov
