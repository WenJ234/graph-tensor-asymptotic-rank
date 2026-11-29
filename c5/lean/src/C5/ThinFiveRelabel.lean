import C5.ThinEdgeRotate
import C5.GroupRankMonotonicity
import WheelGroup

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped BigOperators
noncomputable section

private def thinRotate (j : Fin 5) : Fin 5 ≃ Fin 5 :=
  finRotate 5 ^ ((j.val+1)%5)

theorem thin_rotation_is_actual_relabel (K : Type) [Field K] (j : Fin 5) :
    groupClass (thinRotate j) (thinDyadicCycle K 4) = thinDyadicCycle K j := by
  classical
  let e := thinRotate j
  have hj : e 4 = j := by fin_cases j <;> decide
  have hsucc (x : Fin 5) : e (finRotate 5 x) = finRotate 5 (e x) := by
    fin_cases j <;> fin_cases x <;> decide
  unfold thinDyadicCycle
  change groupMulHom e (∏ i : Fin 5, wireAt K i (finRotate 5 i)^(if i=4 then 1 else 2 : ℕ)) = _
  rw [map_prod, ← e.prod_comp (fun i => wireAt K i (finRotate 5 i)^(if i=j then 1 else 2 : ℕ))]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  change (groupClass e (wireAt K i (finRotate 5 i)))^(if i=4 then 1 else 2 : ℕ)
    = wireAt K (e i) (finRotate 5 (e i))^(if e i=j then 1 else 2 : ℕ)
  rw [group_wireAt,hsucc]
  have hh : e i = j ↔ i = 4 := by rw [← hj]; exact e.injective.eq_iff
  by_cases hi : i = 4
  · simp [hi,hj]
  · simp [hi, show ¬ e i = j from fun he => hi (hh.mp he)]

/-- Reduces the rank hypothesis of the rotated construction to the one
actual copy with its thin edge in the closing position. -/
theorem thin_rotation_rank_le (K : Type) [Field K] (j : Fin 5) :
    asymptoticRank (thinDyadicCycle K j) ≤ asymptoticRank (thinDyadicCycle K 4) := by
  rw [← thin_rotation_is_actual_relabel K j]
  exact C5Certificate.grouped_asymptotic_rank_le (thinRotate j) (thinRotate j).surjective _

#print axioms thin_rotation_rank_le
end
end C5GeneralCycles
