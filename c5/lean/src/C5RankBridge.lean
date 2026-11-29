import CycleRegrouping
import RankPowerCore
import OAI.LinearAlgebra.SpectralBooks.Tensor
import OAI.LinearAlgebra.SpectralBooks.StrassenRank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators
noncomputable section

def tripleFin (q:ℕ) : Triple (Fin q) ≃ Fin (q^3) :=
 ((Equiv.refl (Fin q)).prodCongr finProdFinEquiv).trans
 (finProdFinEquiv.trans (Equiv.cast (congrArg Fin (by ring : q*(q*q) = q^3))))

noncomputable def cycleCoeff (F:Type) [Zero F] [One F] {q:ℕ} (p:Ports (Fin q)) : F :=
 @ite F (Consistent p) (Classical.propDecidable _) 1 0

def CycleRankAtMost (F:Type) [CommSemiring F] (q r:ℕ) : Prop :=
 ∃ f:Fin r→Fin 5→(Bool→Fin q)→F,
 ∀ p:Ports (Fin q), cycleCoeff F p=∑ t,∏ i,f t i (p i)

/-- The five-site coefficient tensor over an arbitrary alphabet of size q. -/
def cycleRaw (F : Type) [Field F] (q : ℕ) : SiteTensor.Raw (Fin 5) F :=
  ⟨fun _ => Bool → Fin q, fun _ => inferInstance, cycleCoeff F⟩

theorem rank_decomposition (F : Type) [Field F] (q : ℕ) :
    CycleRankAtMost F q (SiteTensor.rank (SiteTensor.ofRaw (cycleRaw F q))) := by
  classical
  let r := SiteTensor.rank (SiteTensor.ofRaw (cycleRaw F q))
  have h : Lemmata.TensorRank.Tensor.RankLE (cycleCoeff F (q := q)) r := by
    apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).2
    exact SiteTensor.le_rank (SiteTensor.ofRaw (cycleRaw F q))
  obtain ⟨c,v,h⟩ := h
  refine ⟨fun t i x => (if i = 0 then c t else 1) * v t i x, fun p => ?_⟩
  rw [congrFun h p]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib]
  simp [Lemmata.TensorRank.Tensor.pure]

private theorem coeff_match (F:Type) [Field F] (q:ℕ)
 (a:Fin q×Fin (q^3)) (b:Fin (q^3)×Fin q) (c:Fin q×Fin q) :
 cycleCoeff F (unpack ((tripleFin q).symm a.2,a.1) ((tripleFin q).symm b.1,b.2) c) =
  matrixTensor F (q^3) q q a b c := by
  classical
  unfold cycleCoeff matrixTensor Tensor.matrixCoefficients
  have e := grouped_entry ((tripleFin q).symm a.2,a.1) ((tripleFin q).symm b.1,b.2) c
  unfold MatrixEntry at e
  have eq : Consistent (unpack ((tripleFin q).symm a.2,a.1) ((tripleFin q).symm b.1,b.2) c) ↔
      (a.2=b.1 ∧ b.2=c.1 ∧ c.2=a.1) := by
    rw [e]
    exact and_congr ((tripleFin q).symm.injective.eq_iff) Iff.rfl
  by_cases h : a.2=b.1 ∧ b.2=c.1 ∧ c.2=a.1
  · rw [if_pos (eq.mpr h),if_pos h]
  · rw [if_neg (fun h'=>h (eq.mp h')),if_neg h]

/-- A finite C5 decomposition yields a pinned upstream rectangular tensor decomposition. -/
theorem rectangular_rank_le (F:Type) [Field F] {q r:ℕ} (h:CycleRankAtMost F q r) :
 tensorRank (matrixTensor F (q^3) q q) ≤ r := by
  rcases h with ⟨f,h⟩
  apply tensorRank_le_of_rankAtMost
  let a0 (a:Fin q×Fin (q^3)) : AB (Fin q) := ((tripleFin q).symm a.2,a.1)
  let b0 (b:Fin (q^3)×Fin q) : AB (Fin q) := ((tripleFin q).symm b.1,b.2)
  let FA (t:Fin r) (a:Fin q×Fin (q^3)) : F :=
    f t 0 (fun u=>if u then (a0 a).1.1 else (a0 a).2) *
    f t 2 (fun u=>if u then (a0 a).1.2.2 else (a0 a).1.2.1)
  let FB (t:Fin r) (b:Fin (q^3)×Fin q) : F :=
    f t 1 (fun u=>if u then (b0 b).1.2.1 else (b0 b).1.1) *
    f t 3 (fun u=>if u then (b0 b).2 else (b0 b).1.2.2)
  let FC (t:Fin r) (c:Fin q×Fin q) : F :=
    f t 4 (fun u=>if u then c.2 else c.1)
  refine ⟨FA,FB,FC,?_⟩
  funext a b c
  rw [← coeff_match]
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,Tensor.rankOne]
  have un (j:Fin 5) : (fun u=>unpack (a0 a) (b0 b) c j u) = unpack (a0 a) (b0 b) c j := rfl
  have e0 : unpack (a0 a) (b0 b) c 0 = fun u=>if u then (a0 a).1.1 else (a0 a).2 := by
    funext u; cases u <;> rfl
  have e1 : unpack (a0 a) (b0 b) c 1 = fun u=>if u then (b0 b).1.2.1 else (b0 b).1.1 := by
    funext u; cases u <;> rfl
  have e2 : unpack (a0 a) (b0 b) c 2 = fun u=>if u then (a0 a).1.2.2 else (a0 a).1.2.1 := by
    funext u; cases u <;> rfl
  have e3 : unpack (a0 a) (b0 b) c 3 = fun u=>if u then (b0 b).2 else (b0 b).1.2.2 := by
    funext u; cases u <;> rfl
  have e4 : unpack (a0 a) (b0 b) c 4 = fun u=>if u then c.2 else c.1 := by
    funext u; cases u <;> rfl
  change f t 0 (unpack (a0 a) (b0 b) c 0) *
    (f t 1 (unpack (a0 a) (b0 b) c 1) *
      (f t 2 (unpack (a0 a) (b0 b) c 2) *
        (f t 3 (unpack (a0 a) (b0 b) c 3) * f t 4 (unpack (a0 a) (b0 b) c 4)))) =
    FA t a*FB t b*FC t c
  rw [e0,e1,e2,e3,e4]
  dsimp only [FA,FB,FC]
  ring
/-- Grouping a finite five-site tensor can only decrease its rank. -/
theorem rectangular_rank_le_cycle (F : Type) [Field F] (q : ℕ) :
    tensorRank (matrixTensor F (q^3) q q) ≤
      SiteTensor.rank (SiteTensor.ofRaw (cycleRaw F q)) :=
  rectangular_rank_le F (rank_decomposition F q)

#print axioms rectangular_rank_le_cycle
#print axioms rectangular_rank_le
end
end C5CycleRegrouping
