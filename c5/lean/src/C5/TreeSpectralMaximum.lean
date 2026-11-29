import C5.RootedLevelIsometry
import C5.OddTripodAttainment
import ZhouCopositivity

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open C5GeneralTrees
open scoped BigOperators
noncomputable section

/-- In a metric pulled back from three sites, at least two of four marks
coincide. The resulting four-point comparisons reduce to the triangle
inequality, including repeated and zero-distance marks. -/
private theorem three_site_four_point {I : Type*} (f : I → Fin 3)
    (d : I → I → ℝ) (hz : ∀ i, d i i = 0)
    (hs : ∀ i j, d i j = d j i)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hcol : ∀ i j k, f i = f j → d i k = d j k)
    (r i j l : I) :
    d r j + d i l ≤ max (d r i + d j l) (d r l + d i j) := by
  have hh : f r = f i ∨ f r = f j ∨ f r = f l ∨
      f i = f j ∨ f i = f l ∨ f j = f l := by
    generalize f r = a
    generalize f i = b
    generalize f j = c
    generalize f l = e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> decide
  rcases hh with h|h|h|h|h|h
  · apply le_max_of_le_right
    calc
      d r j + d i l = d i j + d r l := by rw [hcol r i j h,hcol r i l h]
      _ ≤ _ := by rw [add_comm]
  · apply le_max_of_le_left
    calc
      d r j + d i l = d i l := by rw [hcol r j j h,hz,zero_add]
      _ ≤ d i r + d r l := ht i r l
      _ = _ := by rw [hs i r,hcol r j l h]
  · apply le_max_of_le_left
    calc
      d r j + d i l = d j l + d r i := by
        rw [hs j l,hcol l r j h.symm,hs i l,hcol l r i h.symm]
      _ ≤ _ := by rw [add_comm]
  · apply le_max_of_le_left
    have H : d r j = d r i := (hs r j).trans ((hcol j i r h.symm).trans (hs i r))
    rw [H,hcol i j l h]
  · apply le_max_of_le_left
    calc
      d r j + d i l = d r j := by rw [hcol i l l h,hz,add_zero]
      _ ≤ d r i + d i j := ht r i j
      _ = _ := by rw [hcol i l j h,hs l j]
  · apply le_max_of_le_right
    have H : d r j = d r l := (hs r j).trans ((hcol j l r h).trans (hs l r))
    have H' : d i l = d i j := (hs i l).trans ((hcol l j i h.symm).trans (hs j i))
    rw [H,H']

/-- The normalized spectral points with tree four-point wire distances
have an attained perimeter maximum. The upper bound constructs an actual
weighted finite tree from the distances; the lower bound is an actual
grouped maximizing rectangular spectral point with tripod distances. -/
theorem odd_four_point_spectral_maximum (K : Type) [Field K] (k : ℕ) :
    IsGreatest
      {s : ℝ | ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin (2*k+3)) K → _ → Prop),
        (∀ r i j l, rawWireDistance φ 1 r j + rawWireDistance φ 1 i l ≤
          max (rawWireDistance φ 1 r i + rawWireDistance φ 1 j l)
              (rawWireDistance φ 1 r l + rawWireDistance φ 1 i j)) ∧
        s = ∑ i, rawWireDistance φ 1 i (finRotate _ i)}
      ((2*k+2:ℝ)+1/(4*(2*k+1))) := by
  constructor
  · obtain ⟨φ,w,_,hd,hobj⟩ := odd_tripod_attains K k
    refine ⟨φ,?_,hobj.symm⟩
    exact three_site_four_point (foldColor k) (rawWireDistance φ 1)
      (rawWireDistance_self φ 1 zero_le_one) (rawWireDistance_symm φ 1)
      (rawWireDistance_triangle φ 1 zero_le_one) (fun i j l he => by rw [hd,hd]; simp only [treeCutDistance,he])
  · rintro s ⟨φ,hf,rfl⟩
    let d := rawWireDistance φ 1
    have hcp (p : Fin (2*k+3) → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : (∑ i,p i) = 1) :
        2*(∑ i, ∑ j, p i*p j*d i j) ≤ 1 := by
      have hc := GraphTensorVerification.spectral_copositive φ p hp
      change 0 ≤ ∑ i, ∑ j, p i * (1-2*d i j) * p j at hc
      have he (i j : Fin (2*k+3)) :
          p i*(1-2*d i j)*p j = p i*p j-2*(p i*p j*d i j) := by ring
      simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum] at hc
      have hu : (∑ x, p x * ∑ i, p i) = 1 := by
        simp only [hn,mul_one]
      rw [hu] at hc
      linarith
    have H := four_point_cycle_upper d 0 (finRotate _) (k+1) (by omega)
      (by simp; omega) (by intro a b; exact rawLogPrice_nonneg φ zero_le_one _)
      (rawWireDistance_symm φ 1) (rawWireDistance_self φ 1 zero_le_one)
      (rawWireDistance_triangle φ 1 zero_le_one) (hf 0) hcp
    have hv : value ((k+1:ℕ):ℝ) = (2*k+2:ℝ)+1/(4*(2*k+1)) := by
      unfold value
      push_cast
      congr 2 <;> ring
    exact H.trans_eq hv

#print axioms odd_four_point_spectral_maximum
end
end C5GeneralCycles
