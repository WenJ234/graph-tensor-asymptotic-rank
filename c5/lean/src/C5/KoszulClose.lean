import C5.KoszulCoords
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Complex.Module

namespace C5Koszul
open C5CycleRegrouping OddCliquePaper
open Lemmata.TensorRank Lemmata.TensorRank.Tensor
open scoped BigOperators Matrix
noncomputable section

private theorem sliceSum (F : Type) [Field F] (u v : Fin 2) (x : Rect → F) (z : Rect) :
    (∑ y : Rect, c5BinaryCoeff F (c5port (u,v) y z) * x y) =
      if z.1 = u then x (v,z.2) else 0 := by
  classical
  simp only [tensor_entry]
  by_cases hz : z.1 = u
  · have he (y : Rect) : (v = y.1 ∧ y.2 = z.2) ↔ y = (v,z.2) := by
      simp [hz,Prod.ext_iff,eq_comm]
    simp only [hz, and_true, ite_mul, one_mul, zero_mul]
    simp_rw [he]
    simp
  · simp [hz]

private theorem mulVec_c5 (F : Type) [Field F] (x : Ix → F) :
    (fl (c5BinaryCoeff F)) *ᵥ x = fun i =>
      if i.1 = 0 then
        (if i.2.1 = 0 then x (2,(1,i.2.2)) else -x (1,(0,i.2.2)))
      else if i.1 = 1 then
        (if i.2.1 = 0 then -x (2,(0,i.2.2)) else x (0,(0,i.2.2)) - x (2,(1,i.2.2)))
      else
        (if i.2.1 = 0 then x (1,(0,i.2.2)) - x (0,(1,i.2.2)) else x (1,(1,i.2.2))) := by
  classical
  funext ⟨i,⟨r,j⟩⟩
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases r <;>
    simp [Fin.sum_univ_succ,fl,wedge,neg_mul,add_mul,Finset.sum_add_distrib,sliceSum]
  all_goals (try simp only [Finset.sum_neg_distrib, sliceSum]); all_goals ring

theorem c5_fl_det_ne_zero (F : Type) [Field F] : (fl (c5BinaryCoeff F)).det ≠ 0 := by
  classical
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (fl (c5BinaryCoeff F)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_c5] at hx
  have h (i : Fin 3) (r : Fin 2) (j : Fin 8) := congrFun hx (i,(r,j))
  have ha (j : Fin 8) : x (2,(1,j)) = 0 := by simpa using h 0 0 j
  have hb (j : Fin 8) : x (1,(0,j)) = 0 := by simpa using h 0 1 j
  have hc (j : Fin 8) : x (2,(0,j)) = 0 := by simpa using h 1 0 j
  have hd (j : Fin 8) : x (0,(0,j)) = 0 := by simpa [ha] using h 1 1 j
  have he (j : Fin 8) : x (0,(1,j)) = 0 := by simpa [hb] using h 2 0 j
  have hf (j : Fin 8) : x (1,(1,j)) = 0 := by simpa using h 2 1 j
  funext ⟨i,⟨r,j⟩⟩
  fin_cases i <;> fin_cases r
  · exact hd j
  · exact he j
  · exact hb j
  · exact hf j
  · exact hc j
  · exact ha j

theorem c5_affineBorderRank_ge_24 (F : Type) [Field F] :
    24 ≤ affineBorderRank (c5BinaryCoeff F) := by
  classical
  by_contra! h
  let r := affineBorderRank (c5BinaryCoeff F)
  have hc : InAffineZariskiClosure
      {X : Tensor F (Fin 5) (fun _ => Bool → Fin 2) | rank X ≤ r} (c5BinaryCoeff F) :=
    affineBorderRank_mem_closure _
  have hd := determinant_vanishes_on_closure (poly F) _ _ hc (by
    intro y hy
    rw [eval_poly]
    have hfl := rank_fl_le y (show rank y ≤ r from hy)
    have hz : r < 24 := h
    have card : Fintype.card Ix = 48 := by simp [Ix,Rect]
    omega)
  rw [eval_poly] at hd
  exact c5_fl_det_ne_zero F hd

#print axioms c5_affineBorderRank_ge_24
end
end C5Koszul
