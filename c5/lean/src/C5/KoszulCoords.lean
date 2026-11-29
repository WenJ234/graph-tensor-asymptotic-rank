import C5.KoszulBasic
import C5.BorderGrowth

namespace C5Koszul
open C5CycleRegrouping
open Lemmata.TensorRank Lemmata.TensorRank.Tensor
open scoped BigOperators
noncomputable section

abbrev Port := Ports (Fin 2)
abbrev Rect := Fin 2 × Fin 8
abbrev Ix := Fin 3 × Rect

private def a (y : Rect) : AB (Fin 2) := ((tripleFin 2).symm y.2,y.1)
private def b (z : Rect) : AB (Fin 2) := ((tripleFin 2).symm z.2,z.1)
def c5port (x : Fin 2 × Fin 2) (y z : Rect) : Port :=
  unpack (a y) (b z) x

def poly (F : Type) [Field F] : Matrix Ix Ix (MvPolynomial Port F) :=
  fun i j =>
    let p (x : Fin 2 × Fin 2) : MvPolynomial Port F := MvPolynomial.X (c5port x j.2 i.2)
    wedge (p (0,0) + p (1,1)) (p (0,1)) (p (1,0)) i.1 j.1

def fl {S : Type*} [Ring S] (T : Port → S) : Matrix Ix Ix S :=
  fun i j =>
    let p x := T (c5port x j.2 i.2)
    wedge (p (0,0) + p (1,1)) (p (0,1)) (p (1,0)) i.1 j.1

theorem eval_poly (F : Type) [Field F] (T : Port → F) :
    (poly F).map (MvPolynomial.eval T) = fl T := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases j <;> simp [poly,fl,wedge]

theorem tensor_entry (F : Type) [Field F] (x : Fin 2 × Fin 2) (y z : Rect) :
    c5BinaryCoeff F (c5port x y z) =
      if x.2 = y.1 ∧ y.2 = z.2 ∧ z.1 = x.1 then 1 else 0 := by
  classical
  have h : Consistent (c5port x y z) ↔ x.2 = y.1 ∧ y.2 = z.2 ∧ z.1 = x.1 := by
    rw [c5port,grouped_entry]
    simpa [MatrixEntry,a,b] using
      (show (y.2 = z.2 ∧ z.1 = x.1 ∧ x.2 = y.1) ↔
            (x.2 = y.1 ∧ y.2 = z.2 ∧ z.1 = x.1) by aesop)
  unfold c5BinaryCoeff
  change C5CycleRegrouping.cycleCoeff F (c5port x y z) = _
  unfold C5CycleRegrouping.cycleCoeff
  by_cases hp : Consistent (c5port x y z)
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hn => hp (h.mpr hn))]

private def partA {F : Type} [Field F] (f : ∀ i : Fin 5, (Bool → Fin 2) → F) (y : Rect) : F :=
  f 0 (fun k => unpack (a y) (b (0,0)) (0,0) 0 k) *
  f 2 (fun k => unpack (a y) (b (0,0)) (0,0) 2 k)
private def partB {F : Type} [Field F] (f : ∀ i : Fin 5, (Bool → Fin 2) → F) (z : Rect) : F :=
  f 1 (fun k => unpack (a (0,0)) (b z) (0,0) 1 k) *
  f 3 (fun k => unpack (a (0,0)) (b z) (0,0) 3 k)
private def partC {F : Type} [Field F] (f : ∀ i : Fin 5, (Bool → Fin 2) → F)
    (x : Fin 2 × Fin 2) : F := f 4 (fun k => if k then x.2 else x.1)

private theorem pure_at {F : Type} [Field F] (f : ∀ i : Fin 5, (Bool → Fin 2) → F)
    (x : Fin 2 × Fin 2) (y z : Rect) :
    pure f (c5port x y z) = partB f z * partC f x * partA f y := by
  simp only [Lemmata.TensorRank.Tensor.pure,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,partA,partB,partC]
  have h0 : c5port x y z 0 = unpack (a y) (b (0,0)) (0,0) 0 := by funext k; cases k <;> rfl
  have h1 : c5port x y z 1 = unpack (a (0,0)) (b z) (0,0) 1 := by funext k; cases k <;> rfl
  have h2 : c5port x y z 2 = unpack (a y) (b (0,0)) (0,0) 2 := by funext k; cases k <;> rfl
  have h3 : c5port x y z 3 = unpack (a (0,0)) (b z) (0,0) 3 := by funext k; cases k <;> rfl
  have h4 : c5port x y z 4 = fun k => if k then x.2 else x.1 := by funext k; cases k <;> rfl
  change f 0 (c5port x y z 0) *
    (f 1 (c5port x y z 1) * (f 2 (c5port x y z 2) *
      (f 3 (c5port x y z 3) * f 4 (c5port x y z 4)))) = _
  rw [h0,h1,h2,h3,h4]
  ring

theorem rank_fl_pure {F : Type} [Field F]
    (c : F) (f : ∀ i : Fin 5, (Bool → Fin 2) → F) :
    (fl (c • pure f)).rank ≤ 2 := by
  let u := fun z => c * partB f z
  let v := partA f
  let p := partC f
  have hscaled (x : Fin 2 × Fin 2) (y z : Rect) :
      (c • (pure f : Port → F)) (c5port x y z) =
        c * (partB f z * partC f x * partA f y) := by
    change c * pure f (c5port x y z) = _
    rw [pure_at]
  have he : fl (c • pure f) = fun i j =>
      u i.2 * wedge (p (0,0) + p (1,1)) (p (0,1)) (p (1,0)) i.1 j.1 * v j.2 := by
    ext ⟨i,z⟩ ⟨j,y⟩
    fin_cases i <;> fin_cases j <;>
      simp [fl,wedge,hscaled,u,v,p] <;> ring
  rw [he]
  apply lifted_wedge_rank_le_two

theorem rank_fl_le {F : Type} [Field F] (T : Tensor F (Fin 5) (fun _ => Bool → Fin 2))
    {r : ℕ} (h : rank T ≤ r) :
    (fl T).rank ≤ 2*r := by
  obtain ⟨c,v,h⟩ := (rank_le_iff _ _).mp h
  let t := fun k : Fin r => c k • pure (v k)
  have he : fl T = ∑ k : Fin r, fl (t k) := by
    ext ⟨i,z⟩ ⟨j,y⟩
    have hh x : T x = ∑ k : Fin r, t k x := by
      change T x = ∑ k : Fin r, c k * pure (v k) x
      exact congrFun h x
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sum_apply,fl,wedge,hh,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [he]
  exact (matrix_rank_sum_le _ _).trans (by
    calc
      _ ≤ ∑ _k : Fin r, (2 : ℕ) := Finset.sum_le_sum fun k _ => rank_fl_pure (c k) (v k)
      _ = _ := by simp [mul_comm])

#print axioms rank_fl_le
end
end C5Koszul
