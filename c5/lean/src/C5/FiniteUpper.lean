import C5RankBridge
import CycleSurgery

namespace C5CycleRegrouping
open C5CycleSurgery
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem foldAdd (l : List A) (f : A → ℤ) (z : ℤ) :
    l.foldl (fun s t => s + f t) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]

private theorem foldMul (l : List A) (f : A → ℤ) (z : ℤ) :
    l.foldl (fun s t => s * f t) z = z * (l.map f).prod := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp [ih,mul_assoc]

private def ix (p : Bool → Fin 2) : Fin 4 :=
  ⟨2 * (p false).val + (p true).val, by have := (p false).isLt; have := (p true).isLt; omega⟩

private theorem ix_lo (p : Bool → Fin 2) : (ix p).val % 2 = (p true).val := by
  have := (p true).isLt; dsimp [ix]; omega

private theorem ix_hi (p : Bool → Fin 2) : (ix p).val / 2 = (p false).val := by
  have := (p true).isLt; dsimp [ix]; omega

private theorem expand_len : expansion.length = 31 := c5_shape.1

private def term (j : Fin 31) : Term := expansion[j.val]'(by simpa only [expand_len] using j.isLt)

private theorem term_len (j : Fin 31) : (term j).length = 5 := by
  have h := List.all_eq_true.mp c5_shape.2 (term j)
    (List.getElem_mem (l := expansion) (n := j.val) (by simpa only [expand_len] using j.isLt))
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

private def matrixAt (j : Fin 31) (i : Fin 5) : Mat := (term j)[i.val]'(by simpa only [term_len] using i.isLt)

private theorem list_expansion : (List.ofFn term) = expansion := by
  apply List.ext_getElem
  · simp [expand_len]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem list_term (j : Fin 31) : (List.ofFn (matrixAt j)) = term j := by
  apply List.ext_getElem
  · simp [term_len]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem zipOfFn (n : ℕ) (f : Fin n → A) (g : Fin n → B) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i,g i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

private theorem coeff_sum (x : Fin 5 → Fin 4) :
    coeff expansion (List.ofFn fun i => (x i).val) =
      ∑ j : Fin 31, ∏ i : Fin 5, (matrixAt j i)[(x i).val]! := by
  unfold coeff
  rw [foldAdd,zero_add,← list_expansion,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply]
  rw [foldMul,one_mul,← list_term,zipOfFn,List.map_ofFn,List.prod_ofFn]
  rfl

private theorem support_match (p : Ports (Fin 2)) :
    C5CycleSurgery.cycleCoeff (List.ofFn fun i => (ix (p i)).val) =
      @ite ℤ (Consistent p) (Classical.propDecidable _) 1 0 := by
  classical
  have h0 : (List.ofFn fun i => (ix (p i)).val) =
      [(ix (p 0)).val,(ix (p 1)).val,(ix (p 2)).val,(ix (p 3)).val,(ix (p 4)).val] := rfl
  rw [h0]
  simp only [C5CycleSurgery.cycleCoeff,List.tail_cons,List.take_succ_cons,List.take_zero,
    List.cons_append,List.nil_append,List.zip_cons_cons,List.zip_nil_left,List.all_cons,
    List.all_nil, Bool.and_true,ix_lo,ix_hi, Bool.and_eq_true_iff, beq_iff_eq]
  have h : Consistent p ↔ p 0 true = p 1 false ∧ p 1 true = p 2 false ∧
      p 2 true = p 3 false ∧ p 3 true = p 4 false ∧ p 4 true = p 0 false := by
    constructor
    · intro hh; exact ⟨hh 0,hh 1,hh 2,hh 3,hh 4⟩
    · rintro ⟨a,b,c,d,e⟩ i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
  rw [h]
  simp [Fin.val_inj]

theorem binary_cycle_rankAtMost_31 (F : Type) [Field F] : CycleRankAtMost F 2 31 := by
  classical
  refine ⟨fun j i p => ((matrixAt j i)[(ix p).val]! : F), fun p => ?_⟩
  let x : Fin 5 → Fin 4 := fun i => ix (p i)
  have h := c5_every_entry x
  change coeff expansion (List.ofFn fun i => (x i).val) =
    C5CycleSurgery.cycleCoeff (List.ofFn fun i => (x i).val) at h
  rw [coeff_sum,show x = (fun i => ix (p i)) from rfl,support_match] at h
  have hh := congrArg (fun i : ℤ => (i : F)) h
  push_cast at hh
  rw [hh]
  unfold C5CycleRegrouping.cycleCoeff
  split <;> simp_all

theorem binary_cycle_rank_le_31 (F : Type) [Field F] :
    OAI.LinearAlgebra.SpectralBooks.SiteTensor.rank
      (OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw (cycleRaw F 2)) ≤ 31 := by
  apply OAI.LinearAlgebra.SpectralBooks.SiteTensor.rank_le_of_le
  apply (GraphTensorVerification.rankLE_iff_restrict_diag _ _).1
  obtain ⟨f,h⟩ := binary_cycle_rankAtMost_31 F
  refine ⟨fun _ => 1, f, ?_⟩
  funext p
  symm
  simpa [Lemmata.TensorRank.Tensor.pure] using (h p).symm

#print axioms binary_cycle_rank_le_31
end C5CycleRegrouping
