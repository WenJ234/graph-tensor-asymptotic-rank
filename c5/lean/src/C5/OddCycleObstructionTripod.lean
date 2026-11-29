import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import C5.OddFoldColor
import C5.TriangleSpectralFloor
import C5.DeletionSpectralGap
import C5.TripodSpectrum
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice

namespace C5Placement
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification OddCliquePaper C5GeneralCycles
open scoped NNReal
noncomputable section

variable {I K : Type} [Fintype I] [Nonempty I] [Field K]

private theorem wire_eq_mask (a b : I) (hn : a ≠ b) (q : ℕ) [DecidableEq I] :
    wireDimension K a b q = ofRaw (Raw.maskDiagonal K ({a,b} : Finset I) (Fin q)) := by
  let σ : Fin 2 ↪ I := ⟨![a,b], by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all⟩
  change ofRaw ((Raw.diagonal (Fin 2) K (Fin q)).group σ) = _
  apply Raw.ofRaw_group_diagonal_eq_mask σ
  intro i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm


private theorem wire_q_pos (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (a b : I) (q : ℕ) (hq : 0 < q) :
    0 < (φ.val (wireDimension K a b q):ℝ) := by
  have H : (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
    let z : Fin q := ⟨0,hq⟩
    intro he
    have hz := congrFun he (fun _ => z)
    change (Raw.diagonal (Fin 2) K (Fin q)).coeff (fun _ => z) = 0 at hz
    simp [Raw.diagonal,funext_iff] at hz
  have he : wireDimension K a b q ≠ 0 := by
    intro hz
    exact (((Raw.diagonal (Fin 2) K (Fin q)).group_ne_zero_iff ![a,b]).mpr H)
      ((ofRaw_eq_zero_iff _).mp hz)
  exact_mod_cast spectral_value_pos φ he

private theorem wire_q_eval (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (a b : I) (hab : a ≠ b) (q : ℕ) (hq : 0 < q) :
    (φ.val (wireDimension K a b q):ℝ) =
      (q:ℝ)^(rawWireDistance φ 1 a b) := by
  classical
  have hb : (0:ℝ) < 2 := by norm_num
  have hb' : (2:ℝ) ≠ 1 := by norm_num
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hval := wire_q_pos φ a b q hq
  have hL : Real.logb 2 (φ.val (wireDimension K a b q):ℝ) =
      rawWireDistance φ 1 a b * Real.logb 2 q := by
    change _ = (1 * Real.logb 2 (φ.val (wireDimension K a b 2):ℝ)) * Real.logb 2 q
    rw [one_mul,wire_eq_mask a b hab q,wire_eq_mask a b hab 2]
    exact maskDiagonal_log_price φ {a,b} (by simp) hq
  calc
    _ = (2:ℝ)^(Real.logb 2 (φ.val (wireDimension K a b q):ℝ)) :=
      (Real.rpow_logb hb hb' hval).symm
    _ = _ := by rw [hL,mul_comm,Real.rpow_mul hb.le, Real.rpow_logb hb hb' hq']

private theorem fold_separates_edges (k : ℕ) (i : Fin (2*k+3)) :
    foldColor k i ≠ foldColor k (finRotate _ i) := by
  by_cases hlast : i = Fin.last (2*k+2)
  · subst i
    rw [finRotate_last]
    unfold foldColor
    change (if 2*k+2=0 then (2:Fin 3) else if (2*k+2)%2=1 then 0 else 1) ≠ 2
    rw [if_neg (by omega),if_neg (by omega)]
    decide
  · have hi : i.val < 2*k+2 := by
      have hv := i.isLt
      by_contra! he
      exact hlast (Fin.ext (by change i.val = 2*k+2; omega))
    have hrot : finRotate (2*k+3) i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hi
    rw [hrot]
    unfold foldColor
    change (if i.val=0 then (2:Fin 3) else if i.val%2=1 then 0 else 1) ≠
      (if i.val+1=0 then 2 else if (i.val+1)%2=1 then 0 else 1)
    rw [if_neg (by omega : i.val+1 ≠ 0)]
    by_cases h0 : i.val = 0
    · simp [h0]
    · rw [if_neg h0]
      by_cases h : i.val%2=1
      · rw [if_pos h,if_neg (by omega)]
        decide
      · rw [if_neg h,if_pos (by omega)]
        decide

private theorem edgeProduct_q_nonzero (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (q : ℕ) (hq : 0 < q) (l : List (I × I)) : edgeProduct K q l ≠ 0 := by
  have hp : 0 < (φ.val (edgeProduct K q l):ℝ) := by
    let f := normalizedSpectrum.toRingHom φ
    induction l with
    | nil =>
      change 0 < (f 1 : ℝ)
      simp
    | cons e l ih =>
      change 0 < (f (wireDimension K e.1 e.2 q * edgeProduct K q l):ℝ)
      rw [map_mul,NNReal.coe_mul]
      exact mul_pos (wire_q_pos φ e.1 e.2 q hq) ih
  intro h
  have hzero := map_zero (normalizedSpectrum.toRingHom φ)
  rw [h] at hp
  exact (not_lt_of_ge (show (φ.val 0 : ℝ) ≤ 0 by exact_mod_cast hzero.le)) hp

/-- The exact statement of Proposition 7.1 by a different proof. The
maximizing square point pulls back along a proper three-coloring and each
of its wire values dominates the number of deleted-edge branches. -/
theorem odd_cycle_proposition_7_1_via_tripod (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m)
    (q : ℕ) (hq : 0 < q) (hcut : ((2*m+1:ℕ):ℝ)^((2*m+1:ℕ):ℝ) < (q:ℝ)^(2:ℝ)) :
    let N := 2*m+1
    let l := cycleEdges N
    let Q := deletionDirectSum K q l (oneEdgeDeletions l)
    let C := edgeProduct K q l
    (∀ b : Fin N → Bool, Function.Surjective b →
      cutRank (fun i => (boolSite ∘ b) i = 0) K C ≤
        cutRank (fun i => (boolSite ∘ b) i = 0) K Q) ∧
    ∀ (V : Fin N → Type) [∀ i,Fintype (V i)] (T : (∀ i,V i) → K),
      ofCoeffs T = C → ¬ InAffineZariskiClosure {X | ofCoeffs X ≤ Q} T := by
  cases m with
  | zero => omega
  | succ k =>
    dsimp only
    refine ⟨fun b hb => odd_cycle_deleted_cutRank (show Odd (2*(k+1)+1) from ⟨k+1,by omega⟩)
      K q hq b hb,?_⟩
    intro V _ T he hz
    let N := 2*k+3
    let l := cycleEdges N
    let x : ℝ := (q:ℝ)^(2/(N:ℝ))
    obtain ⟨φ,hφ⟩ := square_spectral_point_floor K
    let ψ := groupSpectralPoint (foldColor k) (fold_color_surjective k) φ
    have hlen : l.length=N := List.length_ofFn
    have hN : 0 < (N:ℝ) := by positivity
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have hbase : (1:ℝ) ≤ q := by exact_mod_cast hq
    have Hcut : (N:ℝ)^(N:ℝ) < (q:ℝ)^(2:ℝ) := by
      simpa [N, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_assoc] using hcut
    have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ (N:ℝ)^(N:ℝ)) Hcut (one_div_pos.mpr hN)
    rw [← Real.rpow_mul hN.le, ← Real.rpow_mul hq'.le,
      show (N:ℝ)*(1/(N:ℝ))=1 by field_simp,Real.rpow_one] at hroot
    have hx : (l.length:ℝ) < x := by simpa [hlen,x,div_eq_mul_inv] using hroot
    have hval : ∀ e ∈ l, x ≤ (ψ.val (wireDimension K e.1 e.2 q):ℝ) := by
      intro e h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      have hf := fold_separates_edges k i
      have heij : i ≠ finRotate N i := fun h => hf (congrArg (foldColor k) h)
      rw [wire_q_eval ψ _ _ heij q hq]
      apply Real.rpow_le_rpow_of_exponent_le hbase
      have H := hφ _ _ hf
      have Hb : (2:ℝ)/(N:ℝ) ≤ 2/3 := by
        apply (div_le_div_iff₀ hN (by norm_num : (0:ℝ)<3)).2
        dsimp [N]; push_cast; nlinarith [show 0 ≤ (k:ℝ) by positivity]
      exact Hb.trans (by simpa only [ψ,C5GeneralTrees.grouped_wire_distance] using H)
    have Hgap := strict_deleted_spectral_gap ψ q x l hx hval (edgeProduct_q_nonzero ψ q hq l)
    have Hmono := C5Degeneration.spectral_of_zariski_restrictions ψ _ T hz
    rw [he] at Hmono
    exact (not_lt_of_ge Hmono) Hgap

#print axioms odd_cycle_proposition_7_1_via_tripod
end
end C5Placement
