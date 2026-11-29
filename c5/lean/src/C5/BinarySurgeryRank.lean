import C5.BinarySurgeryIterate
import RankPowerCore
import OAI.LinearAlgebra.SpectralBooks.StrassenRank

namespace C5CycleSurgery
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators
noncomputable section

def binaryCycleEntries (F : Type) [Field F] (k : ℕ)
    (x : Fin (binaryPorts k + 1) → BPort) : F :=
  closedCoeff F (x 0) (List.ofFn (Fin.tail x))

def binaryCycleRaw (F : Type) [Field F] (k : ℕ) : Raw (Fin (binaryPorts k+1)) F :=
  ⟨fun _ => BPort,fun _ => inferInstance,binaryCycleEntries F k⟩

theorem binary_surgery_rank (F : Type) [Field F] (k : ℕ) :
    rank (ofRaw (binaryCycleRaw F k)) ≤ 2^(2*k+3)-1 := by
  classical
  let r := Fintype.card (binaryTerms k)+1
  rw [← binary_term_length k]
  change rank (ofCoeffs (binaryCycleEntries F k)) ≤ r
  apply rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).mp
  let E : Option (binaryTerms k) ≃ Fin r :=
    Fintype.equivOfCardEq (by simp [r])
  let D := binaryExpansion F k
  let M : Option (binaryTerms k) → Fin (binaryPorts k+1) → BPort → F :=
    Option.elim' (Fin.cons (idLocal F) D.exceptional)
      (fun j => Fin.cons (outerLocal (D.u j) (D.v j)) (D.regular j))
  refine ⟨fun _ => 1, fun j => M (E.symm j), ?_⟩
  funext x
  change binaryCycleEntries F k x =
    ∑ j : Fin r, 1 * ∏ i, M (E.symm j) i (x i)
  simp only [one_mul]
  rw [Equiv.sum_comp E.symm (fun j => ∏ i, M j i (x i)), Fintype.sum_option]
  simp only [M,Option.elim'_none,Option.elim'_some,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change closedCoeff F (x 0) (List.ofFn (Fin.tail x)) = D.eval (x 0) (Fin.tail x)
  exact (binary_expansion_coeff F k _ _).symm

#print axioms binary_surgery_rank
end
end C5CycleSurgery
