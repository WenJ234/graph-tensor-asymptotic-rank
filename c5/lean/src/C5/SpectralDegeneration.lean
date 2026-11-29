import C5.SmallPowerSpan
import RankPowerCore

namespace C5Degeneration
open OddCliquePaper
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Lemmata.TensorRank.Tensor
open scoped BigOperators NNReal
noncomputable section

variable {F I : Type} [Field F] [Fintype I] [Nonempty I] [DecidableEq I]

private theorem coeffs_smul_le {W : I → Type} [∀ i, Fintype (W i)]
    (c : F) (T : (∀ i, W i) → F) :
    ofCoeffs (c • T) ≤ ofCoeffs T := by
  classical
  let k : I := Classical.choice inferInstance
  let d (i : I) := if i = k then c else (1 : F)
  apply ofRaw_le_iff.mpr
  change Crossing.IsRestriction (c • T) T
  refine ⟨fun i a b => d i * if b = a then 1 else 0, fun x => ?_⟩
  have hd : ∏ i, d i = c := by simp [d]
  have he (y : ∀ i, W i) :
      (∏ i, d i * (if y i = x i then (1 : F) else 0)) =
        c * (if y = x then 1 else 0) := by
    rw [Finset.prod_mul_distrib,hd,Fintype.prod_boole]
    simp only [funext_iff]
  change c * T x = _
  simp_rw [he, mul_left_comm (T _) c, ← Finset.mul_sum]
  simp [mul_ite]

variable (f : normalizedSpectrum ((· ≤ ·) : TensorClass I F → _ → Prop))

private theorem coeffValue_finset_le {W : I → Type} [∀ i, Fintype (W i)] {A : Type*}
    (s : Finset A) (g : A → (∀ i, W i) → F) :
    coeffValue f (∑ a ∈ s, g a) ≤ ∑ a ∈ s, coeffValue f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hr : ofCoeffs (g i + ∑ a ∈ s, g a) ≤
        ofCoeffs (g i) + ofCoeffs (∑ a ∈ s, g a) :=
      ofRaw_le_iff.mpr (ordinary_add_restricts _ _)
    have h := f.2.2.2.2.2 _ _ hr
    change coeffValue f (g i + ∑ a ∈ s, g a) ≤
      normalizedSpectrum.toRingHom f (ofCoeffs (g i) + ofCoeffs (∑ a ∈ s, g a)) at h
    rw [map_add] at h
    change _ ≤ coeffValue f (g i) + coeffValue f (∑ a ∈ s, g a) at h
    exact h.trans (by gcongr)

/-- Proposition 7.1's passage from restriction to affine degeneration for
every normalized spectral point. Only polynomial-size span overhead is lost. -/
theorem spectral_of_zariski_restrictions {V : I → Type} [∀ i, Fintype (V i)]
    (Q : TensorClass I F) (T : (∀ i, V i) → F)
    (h : InAffineZariskiClosure {X | ofCoeffs X ≤ Q} T) :
    f.val (ofCoeffs T) ≤ f.val Q := by
  classical
  let a := f.val (ofCoeffs T)
  let b := f.val Q
  change (a : ℝ) ≤ (b : ℝ)
  apply le_of_polynomial_power_le a.coe_nonneg b.coe_nonneg (Fintype.card (∀ i, V i))
  intro n hn
  obtain ⟨A,c,hA,hcard,hpow⟩ := small_power_span n T _ h
  have hf (Y : (∀ i, V i) → F) :
      coeffValue f (power Y n) = (f.val (ofCoeffs Y))^n := by
    change normalizedSpectrum.toRingHom f (ofCoeffs (power Y n)) = _
    rw [GraphTensorVerification.ofCoeffs_power,map_pow]
    rfl
  have hs : a^n ≤ ∑ Y ∈ A, coeffValue f (c Y • power Y n) := by
    rw [← hf T,hpow]
    exact coeffValue_finset_le f A _
  have hy (Y) (hY : Y ∈ A) :
      coeffValue f (c Y • power Y n) ≤ b^n := by
    have hh := f.2.2.2.2.2 _ _ (coeffs_smul_le (c Y) (power Y n))
    change coeffValue f (c Y • power Y n) ≤ coeffValue f (power Y n) at hh
    rw [hf] at hh
    exact hh.trans (pow_le_pow_left' (f.2.2.2.2.2 _ _ (hA Y hY)) _)
  have hbound : a^n ≤ ((n+1)^Fintype.card (∀ i, V i) : ℕ) * b^n := by
    apply hs.trans ((Finset.sum_le_sum hy).trans _)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  exact_mod_cast hbound

#print axioms spectral_of_zariski_restrictions
end
end C5Degeneration
