import C5.SpectralDegeneration
import C5.PolygonPrice

namespace C5Placement
open OddCliquePaper
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- Once the regular polygon spectral evaluation supplies the listed
values, the degeneration obstruction holds on the full affine closure. -/
theorem no_degeneration_at_polygon_prices {F I : Type} [Field F] [Fintype I]
    [Nonempty I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
    (f : normalizedSpectrum ((· ≤ ·) : TensorClass I F → _ → Prop))
    (Q : TensorClass I F) (T : (∀ i, V i) → F)
    (n m : ℝ) (hn : 0 < n) (hm : 0 < m) (hcut : m^m < n^(2:ℝ))
    (hQ : (f.val Q : ℝ) = m * n^(2*(m-1)/m))
    (hT : (f.val (ofCoeffs T) : ℝ) = n^(2:ℝ)) :
    ¬ InAffineZariskiClosure {X | ofCoeffs X ≤ Q} T := by
  intro h
  have hh := C5Degeneration.spectral_of_zariski_restrictions f Q T h
  have hR : (f.val (ofCoeffs T) : ℝ) ≤ (f.val Q : ℝ) := hh
  rw [hQ,hT] at hR
  exact (not_lt_of_ge hR) (polygon_price_separates n m hn hm hcut)

#print axioms no_degeneration_at_polygon_prices
end C5Placement
