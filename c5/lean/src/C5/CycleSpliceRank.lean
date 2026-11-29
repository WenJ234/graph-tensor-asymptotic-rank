import C5.GeneralThinRankStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators
noncomputable section

abbrev SquarePort (q : ℕ) := Fin q × Fin q

/-- Keep the old tail sites and replace its first site by the positions of
the second factor. The outgoing label of the old first site is contracted
with the incoming label of the new first site. -/
def spliceCoeffs {K : Type} [Field K] {q s t : ℕ}
    (A : (Fin (s+1) → SquarePort q) → K)
    (B : (Fin (t+1) → SquarePort q) → K)
    (u : Sum (Fin (t+1)) (Fin s) → SquarePort q) : K :=
  ∑ z : Fin q,
    A (Fin.cons ((u (.inl 0)).1,z) (fun i => u (.inr i))) *
    B (Fin.cons (z,(u (.inl 0)).2) (fun i => u (.inl i.succ)))

private theorem sum_three_transpose {K : Type} [CommSemiring K]
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (g : I → J → L → K) :
    (∑ i,∑ j,∑ l,g i j l) = ∑ j,∑ l,∑ i,g i j l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

/-- Actual rank cost of contracting two first site coefficients. Each
pair of input decomposition summands remains one output simple tensor. -/
theorem rank_splice_coeff_le {K : Type} [Field K] {q s t : ℕ}
    (A : (Fin (s+1) → SquarePort q) → K)
    (B : (Fin (t+1) → SquarePort q) → K) :
    rank (ofCoeffs (spliceCoeffs A B)) ≤ rank (ofCoeffs A) * rank (ofCoeffs B) := by
  classical
  let a := rank (ofCoeffs A)
  let b := rank (ofCoeffs B)
  obtain ⟨w,f,hA⟩ := (GraphTensorVerification.rankLE_iff_restrict_diag A a).mpr (SiteTensor.le_rank _)
  obtain ⟨v,g,hB⟩ := (GraphTensorVerification.rankLE_iff_restrict_diag B b).mpr (SiteTensor.le_rank _)
  have E : Fin (a*b) ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp)
  let loc (j : Fin a) (k : Fin b) (p : SquarePort q) :=
    ∑ z : Fin q, f j 0 (p.1,z)*g k 0 (z,p.2)
  let F (jk : Fin a × Fin b) (i : Sum (Fin (t+1)) (Fin s)) : SquarePort q → K :=
    Sum.elim (Fin.cons (loc jk.1 jk.2) (fun l => g jk.2 l.succ))
      (fun l => f jk.1 l.succ) i
  apply rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
  refine ⟨fun l => w (E l).1 * v (E l).2, fun l => F (E l), ?_⟩
  funext u
  change spliceCoeffs A B u = ∑ l : Fin (a*b), w (E l).1*v (E l).2 * ∏ i,F (E l) i (u i)
  rw [Equiv.sum_comp E (fun jk => w jk.1*v jk.2*∏ i, F jk i (u i)),Fintype.sum_prod_type]
  let p := u (.inl 0)
  let Arest (j : Fin a) := ∏ i : Fin s, f j i.succ (u (.inr i))
  let Brest (k : Fin b) := ∏ i : Fin t, g k i.succ (u (.inl i.succ))
  have ha (z : Fin q) :
      A (Fin.cons (p.1,z) (fun i => u (.inr i))) =
        ∑ j : Fin a, w j * (f j 0 (p.1,z) * Arest j) := by
    rw [congrFun hA _]
    simp only [Lemmata.TensorRank.Tensor.pure,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Arest]
  have hb (z : Fin q) :
      B (Fin.cons (z,p.2) (fun i => u (.inl i.succ))) =
        ∑ k : Fin b, v k * (g k 0 (z,p.2) * Brest k) := by
    rw [congrFun hB _]
    simp only [Lemmata.TensorRank.Tensor.pure,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Brest]
  change (∑ z, A (Fin.cons (p.1,z) (fun i => u (.inr i))) *
    B (Fin.cons (z,p.2) (fun i => u (.inl i.succ)))) = _
  simp_rw [ha,hb,Finset.sum_mul,Finset.mul_sum]
  rw [sum_three_transpose]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.prod_sum_type]
  simp only [F,Sum.elim_inl,Sum.elim_inr,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change _ = w j * v k * ((loc j k p * Brest k) * Arest j)
  unfold loc
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

#print axioms rank_splice_coeff_le
end
end C5GeneralCycles
