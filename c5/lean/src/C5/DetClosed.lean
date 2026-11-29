import BorderPowerSpan
import Mathlib.LinearAlgebra.Matrix.Rank

namespace C5Koszul
open OddCliquePaper
noncomputable section

/-- A square flattening with polynomial entries remains singular on the
affine Zariski closure if it has deficient rank on the defining set. -/
theorem determinant_vanishes_on_closure {F A J : Type*} [Field F]
    [Fintype J] [DecidableEq J] (P : Matrix J J (MvPolynomial A F))
    (S : Set (A → F)) (x : A → F)
    (h : InAffineZariskiClosure S x)
    (hr : ∀ y ∈ S, (P.map (MvPolynomial.eval y)).rank < Fintype.card J) :
    (P.map (MvPolynomial.eval x)).det = 0 := by
  have he (y : A → F) :
      MvPolynomial.eval y P.det = (P.map (MvPolynomial.eval y)).det :=
    (MvPolynomial.eval y).map_det P
  rw [← he]
  apply h P.det
  intro y hy
  rw [he]
  by_contra hn
  exact (Nat.ne_of_lt (hr y hy)) (Matrix.rank_of_det_ne_zero hn)

#print axioms determinant_vanishes_on_closure
end
end C5Koszul
