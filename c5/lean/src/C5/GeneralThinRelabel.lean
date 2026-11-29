import C5.GeneralThinRotation
import C5.GroupRankMonotonicity
import WheelGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

private def oddThinRotate {k : ℕ} (j : Fin (2*k+3)) : Fin (2*k+3) ≃ Fin (2*k+3) :=
  Equiv.addRight (j - Fin.last (2*k+2))

theorem odd_thin_rotation_relabel (K : Type) [Field K] (k : ℕ) (j : Fin (2*k+3)) :
    groupClass (oddThinRotate j) (oddThinDyadicCycle K k (Fin.last (2*k+2))) =
      oddThinDyadicCycle K k j := by
  classical
  let e := oddThinRotate j
  let last := Fin.last (2*k+2)
  have hj : e last = j := by
    change last + (j-last) = j
    abel
  have hsucc (i : Fin (2*k+3)) : e (finRotate (2*k+3) i) = finRotate (2*k+3) (e i) := by
    rw [finRotate_succ_apply,finRotate_succ_apply]
    change (i+1)+(j-last) = (i+(j-last))+1
    abel
  unfold oddThinDyadicCycle
  change groupMulHom e (∏ i : Fin (2*k+3), wireAt K i (finRotate _ i)^(if i=last then 1 else 2 : ℕ)) = _
  rw [map_prod, ← e.prod_comp (fun i => wireAt K i (finRotate (2*k+3) i)^(if i=j then 1 else 2 : ℕ))]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  change (groupClass e (wireAt K i (finRotate _ i)))^(if i=last then 1 else 2 : ℕ)
    = wireAt K (e i) (finRotate _ (e i))^(if e i=j then 1 else 2 : ℕ)
  rw [group_wireAt,hsucc]
  have hh : e i = j ↔ i = last := by rw [← hj]; exact e.injective.eq_iff
  by_cases hi : i=last
  · simp [hi,hj]
  · simp [hi,show ¬ e i=j from fun he => hi (hh.mp he)]

theorem odd_thin_rotation_rank_le (K : Type) [Field K] (k : ℕ) (j : Fin (2*k+3)) :
    asymptoticRank (oddThinDyadicCycle K k j) ≤
      asymptoticRank (oddThinDyadicCycle K k (Fin.last (2*k+2))) := by
  rw [← odd_thin_rotation_relabel]
  exact C5Certificate.grouped_asymptotic_rank_le (oddThinRotate j) (oddThinRotate j).surjective _

#print axioms odd_thin_rotation_relabel
#print axioms odd_thin_rotation_rank_le
end
end C5GeneralCycles
