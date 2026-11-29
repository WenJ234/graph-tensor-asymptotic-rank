import C5.DetClosed
import C5.MatrixRankSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace C5Koszul
open scoped BigOperators Matrix
noncomputable section

def wedge {S : Type*} [Ring S] (a b c : S) : Matrix (Fin 3) (Fin 3) S :=
  !![0,-c,b; c,0,-a; -b,a,0]

variable {F I J : Type*} [Field F]

theorem wedge_rank_le_two (a b c : F) : (wedge a b c).rank ≤ 2 := by
  classical
  let M := wedge a b c
  by_cases h : ![a,b,c] = 0
  · have ha := congrFun h (0 : Fin 3)
    have hb := congrFun h (1 : Fin 3)
    have hc := congrFun h (2 : Fin 3)
    change a = 0 at ha
    change b = 0 at hb
    change c = 0 at hc
    subst a; subst b; subst c
    have hz : wedge (0 : F) 0 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [wedge]
    simp [hz]
  · have hk : ![a,b,c] ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      fin_cases i <;> simp [M,wedge,Matrix.mulVec, dotProduct,Fin.sum_univ_succ] <;> ring
    have hK : 0 < Module.finrank F (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_,hk⟩, by
        intro hh
        exact h (congrArg Subtype.val hh)⟩
    have hn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi_fintype] at hn
    norm_num at hn
    change Module.finrank F (LinearMap.range M.mulVecLin) ≤ 2
    omega

theorem lifted_wedge_rank_le_two [Fintype J] (u : I → F) (v : J → F) (a b c : F) :
    (Matrix.of (fun (i : Fin 3 × I) (j : Fin 3 × J) =>
      u i.2 * wedge a b c i.1 j.1 * v j.2)).rank ≤ 2 := by
  classical
  let D : Matrix (Fin 3 × I) (Fin 3) F := fun i t => if i.1 = t then u i.2 else 0
  let E : Matrix (Fin 3) (Fin 3 × J) F := fun t j => if t = j.1 then v j.2 else 0
  have he : D * wedge a b c * E = Matrix.of (fun i j =>
      u i.2 * wedge a b c i.1 j.1 * v j.2) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp [D,E,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [← he]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (wedge_rank_le_two a b c))

#print axioms lifted_wedge_rank_le_two
end
end C5Koszul
