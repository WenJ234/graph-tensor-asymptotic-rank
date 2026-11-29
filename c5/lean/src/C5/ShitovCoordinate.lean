import C5.ShitovChart
import C5.RankMinimal
import C5.RectangleRotation

namespace C5Shitov
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {m r : ℕ}

private def entry (x : Two F m) (p : Fin 2 × Fin m) : F :=
  if p.1 = 0 then x.1 p.2 else x.2 p.2

private def readEntry (p : Fin 2 × Fin m) : Two F m →ₗ[F] F :=
  if p.1 = 0 then (LinearMap.proj p.2).comp (LinearMap.fst F _ _)
  else (LinearMap.proj p.2).comp (LinearMap.snd F _ _)

private theorem readEntry_apply (p : Fin 2 × Fin m) (x : Two F m) :
    readEntry p x = entry x p := by
  classical
  by_cases h : p.1 = 0 <;> simp [h,readEntry,entry]

private def input (b : Fin r → Fin 2 × Fin m → F) : Two F m →ₗ[F] Factors F r :=
  LinearMap.pi (fun i => ∑ p : Fin 2 × Fin m, b i p • readEntry p)

private theorem input_apply (b : Fin r → Fin 2 × Fin m → F) (x : Two F m) (i : Fin r) :
    input b x i = ∑ p : Fin 2 × Fin m, b i p * entry x p := by
  simp [input,LinearMap.sum_apply,readEntry_apply,smul_eq_mul]

private def output (c : Fin r → Fin m × Fin 2 → F) : Factors F r →ₗ[F] Two F m :=
  (LinearMap.pi (fun j => ∑ i : Fin r, c i (j,0) • LinearMap.proj i)).prod
  (LinearMap.pi (fun j => ∑ i : Fin r, c i (j,1) • LinearMap.proj i))

private theorem output_apply (c : Fin r → Fin m × Fin 2 → F) (u : Factors F r)
    (p : Fin 2) (j : Fin m) :
    entry (output c u) (p,j) = ∑ i, c i (j,p) * u i := by
  have h : p = 0 ∨ p = 1 := by omega
  rcases h with rfl|rfl <;> simp [entry,output,LinearMap.sum_apply,smul_eq_mul]

private theorem contracts
    (a : Fin r → Fin 2 × Fin 2 → F) (b : Fin r → Fin 2 × Fin m → F)
    (c : Fin r → Fin m × Fin 2 → F)
    (h : matrixTensor F 2 m 2 = fun x y z => ∑ i, Tensor.rankOne (a i) (b i) (c i) x y z)
    (u v : Fin 2) (x : Two F m) (p : Fin 2) (j : Fin m) :
    entry (output c ((fun i => a i (u,v)) * input b x)) (p,j) =
      if p = u then entry x (v,j) else 0 := by
  classical
  rw [output_apply]
  simp only [Pi.mul_apply,input_apply,Finset.mul_sum]
  have hmul (i : Fin r) (y : Fin 2 × Fin m) :
      c i (j,p) * (a i (u,v) * (b i y * entry x y)) =
      Tensor.rankOne (a i) (b i) (c i) (u,v) y (j,p) * entry x y := by
    simp only [Tensor.rankOne]
    ring
  simp only [hmul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hs (y : Fin 2 × Fin m) :
      (∑ i, Tensor.rankOne (a i) (b i) (c i) (u,v) y (j,p)) =
      matrixTensor F 2 m 2 (u,v) y (j,p) := by
    exact (congrFun (congrFun (congrFun h (u,v)) y) (j,p)).symm
  simp only [hs,Tensor.matrixCoefficients]
  by_cases hp : p = u
  · subst p
    have he (y : Fin 2 × Fin m) : (v = y.1 ∧ y.2 = j) ↔ y = (v,j) := by
      simp [Prod.ext_iff,eq_comm]
    simp only [and_true, ite_mul, one_mul, zero_mul]
    simp_rw [he]
    simp
  · simp [hp]

private theorem pair_ext_entry {x y : Two F m}
    (h : ∀ p : Fin 2, ∀ j : Fin m, entry x (p,j) = entry y (p,j)) : x = y := by
  apply Prod.ext <;> funext j
  · simpa [entry] using h 0 j
  · simpa [entry] using h 1 j

theorem rectangle_seven_half_lower [Infinite F] (m : ℕ) :
    7*m ≤ 2*tensorRank (matrixTensor F 2 m 2) := by
  obtain ⟨a,b,c,h,hn⟩ := C5CycleRegrouping.nonzero_first_factors (matrixTensor F 2 m 2)
  have hn' (i) : a i (0,0) ≠ 0 ∨ a i (1,0) ≠ 0 ∨ a i (0,1) ≠ 0 ∨ a i (1,1) ≠ 0 := by
    obtain ⟨⟨u,v⟩,huv⟩ := hn i
    have hu : u=0 ∨ u=1 := by omega
    have hv : v=0 ∨ v=1 := by omega
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> tauto
  apply arbitrary_factors_bound (input b) (output c)
    (fun i => a i (0,0)) (fun i => a i (1,0)) (fun i => a i (0,1)) (fun i => a i (1,1)) hn'
  all_goals
    intro x
    apply pair_ext_entry
    intro p j
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl|rfl <;> rw [contracts a b c h] <;> simp [entry]

theorem binary_cycle_rank_ge_28 (F : Type) [Field F] [Infinite F] :
    28 ≤ SiteTensor.rank (SiteTensor.ofRaw (C5CycleRegrouping.cycleRaw F 2)) := by
  have h := rectangle_seven_half_lower (F := F) 8
  have hr := C5CycleRegrouping.rectangle_rotate F 2 8
  have hc := C5CycleRegrouping.rectangular_rank_le_cycle F 2
  change tensorRank (matrixTensor F 8 2 2) ≤ _ at hc
  omega

#print axioms binary_cycle_rank_ge_28
end
end C5Shitov
