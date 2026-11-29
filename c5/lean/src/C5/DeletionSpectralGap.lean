import C5.PolygonWireCombination

namespace C5Placement
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification OddCliquePaper
open scoped NNReal
noncomputable section

variable {I K : Type} [Fintype I] [Nonempty I] [Field K]

/-- For any fixed nonnegative wire values, a lower bound on each removed
factor bounds the entire deletion sum relative to the original product. -/
private theorem lower_times_deletions {A : Type} (v : A → ℝ)
    (hv : ∀ a, 0 ≤ v a) (x : ℝ) (l : List A)
    (h : ∀ a ∈ l, x ≤ v a) :
    x * (((oneEdgeDeletions l).map fun w => (w.map v).prod).sum) ≤
      (l.length:ℝ) * (l.map v).prod := by
  induction l with
  | nil => simp [oneEdgeDeletions]
  | cons a l ih =>
    have hprod : 0 ≤ (l.map v).prod := List.prod_nonneg (by
      intro b hb
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      exact hv c)
    have H1 := mul_le_mul_of_nonneg_right (h a List.mem_cons_self) hprod
    have H2 := mul_le_mul_of_nonneg_left
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb))) (hv a)
    simp only [oneEdgeDeletions,List.map_cons,List.map_map,List.prod_cons,
      Function.comp_def,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [List.sum_map_mul_left]
    nlinarith only [H1,H2]

/-- This is an alternate §7.1 certificate: the values need not be equal,
but must all exceed the number of deletion branches. -/
theorem strict_deleted_spectral_gap (φ : normalizedSpectrum ((· ≤ ·) : TensorClass I K → _ → Prop))
    (q : ℕ) (x : ℝ) (l : List (I × I)) (hx : (l.length:ℝ) < x)
    (hval : ∀ e ∈ l, x ≤ (φ.val (wireDimension K e.1 e.2 q):ℝ))
    (hne : edgeProduct K q l ≠ 0) :
    (φ.val (deletionDirectSum K q l (oneEdgeDeletions l)):ℝ) <
      (φ.val (edgeProduct K q l):ℝ) := by
  let f := normalizedSpectrum.toRingHom φ
  let v : I × I → ℝ := fun e => (f (wireDimension K e.1 e.2 q):ℝ)
  have hv : ∀ e, 0 ≤ v e := fun _ => NNReal.coe_nonneg _
  have hprod (w : List (I × I)) : (f (edgeProduct K q w):ℝ) = (w.map v).prod := by
    induction w with
    | nil => simp [edgeProduct]
    | cons e w ih => simp only [edgeProduct,List.map_cons,List.prod_cons,map_mul,NNReal.coe_mul]
                     rw [← ih]
                     rfl
  have hsum (ws : List (List (I × I))) :
      (f ((ws.map (edgeProduct K q)).sum):ℝ) = ((ws.map fun w => (w.map v).prod).sum) := by
    induction ws with
    | nil => simp
    | cons w ws ih => simp [hprod,ih]
  have H := lower_times_deletions v hv x l hval
  rw [← hprod l, ← hsum] at H
  have hpos : 0 < (f (edgeProduct K q l):ℝ) := by
    exact_mod_cast spectral_value_pos φ hne
  have hx' : 0 < x := (Nat.cast_nonneg _).trans_lt hx
  have HC := H.trans_lt (mul_lt_mul_of_pos_right hx hpos)
  exact lt_of_mul_lt_mul_left HC hx'.le

#print axioms strict_deleted_spectral_gap
end
end C5Placement
