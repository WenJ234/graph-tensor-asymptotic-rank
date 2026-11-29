import C5.TreeCentroidMass
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose

namespace C5GeneralTrees
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators
noncomputable section

theorem three_distance_tripod (d : Fin 3 → Fin 3 → ℝ)
    (hself : ∀ i, d i i=0) (hcomm : ∀ i j, d i j=d j i)
    (htri : ∀ i j k, d i k ≤ d i j+d j k) :
    ∃ w : Fin 3 → ℝ, (∀ e, 0 ≤ w e) ∧
      ∀ i j, d i j = treeCutDistance (fun e i => decide (e=i)) w i j := by
  let a := d 0 1
  let b := d 0 2
  let c := d 1 2
  let w : Fin 3 → ℝ := ![(a+b-c)/2,(a+c-b)/2,(b+c-a)/2]
  refine ⟨w,?_,?_⟩
  · intro e
    fin_cases e
    · change 0 ≤ (a+b-c)/2
      have h := htri 1 0 2
      rw [hcomm 1 0] at h
      dsimp [a,b,c]
      linarith
    · change 0 ≤ (a+c-b)/2
      dsimp [a,b,c]
      linarith [htri 0 1 2]
    · change 0 ≤ (b+c-a)/2
      have h := htri 0 2 1
      rw [hcomm 2 1] at h
      dsimp [a,b,c]
      linarith
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [treeCutDistance,Fin.sum_univ_succ,w,a,b,c,
        Matrix.cons_val_zero,Matrix.cons_val_succ,hself] <;>
      first | linarith | linarith [hcomm 1 0, hcomm 2 0, hcomm 2 1]

variable {I J K : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Field K]

theorem grouped_wire_distance (σ : I → J) (hs : Function.Surjective σ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (i j : I) :
    rawWireDistance (groupSpectralPoint σ hs φ) 1 i j =
      rawWireDistance φ 1 (σ i) (σ j) := by
  unfold rawWireDistance rawLogPrice
  simp only [one_mul]
  change Real.logb _ (φ.val (ofRaw (((Raw.diagonal (Fin 2) K (Fin 2)).group ![i,j]).group σ)) : ℝ) = _
  rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent _ _ _)]
  have h : σ ∘ (![i,j] : Fin 2 → I) = ![σ i,σ j] := by
    funext a
    fin_cases a <;> rfl
  rw [h]

/-- The pullback of any normalized three-party spectral point has tripod
wire distances, including the case of repeated marks or zero-length branches. -/
theorem grouped_spectrum_tripod (σ : I → Fin 3) (hs : Function.Surjective σ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    ∃ w : Fin 3 → ℝ, (∀ e, 0 ≤ w e) ∧
      ∀ i j, rawWireDistance (groupSpectralPoint σ hs φ) 1 i j =
        treeCutDistance (fun e i => decide (e=σ i)) w i j := by
  obtain ⟨w,hw,h⟩ := three_distance_tripod (rawWireDistance φ 1)
    (rawWireDistance_self φ 1 zero_le_one) (rawWireDistance_symm φ 1)
    (rawWireDistance_triangle φ 1 zero_le_one)
  exact ⟨w,hw,fun i j => (grouped_wire_distance σ hs φ i j).trans (h (σ i) (σ j))⟩

#print axioms grouped_spectrum_tripod
end
end C5GeneralTrees
