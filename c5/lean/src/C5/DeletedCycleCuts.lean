import C5.OddCutWitness
import CutGroupingRank
import WheelCutTensor
import WireDimension
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Rotate

namespace C5Placement
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification
open scoped NNReal

noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

def edgeProduct (K : Type) [Field K] (q : ℕ) (es : List (I × I)) : TensorClass.{0} I K :=
  (es.map fun e => wireDimension K e.1 e.2 q).prod

def crosses (b : I → Bool) (e : I × I) : ℕ := if b e.1 ≠ b e.2 then 1 else 0
def cutCount (b : I → Bool) (es : List (I × I)) : ℕ := (es.map (crosses b)).sum

private theorem group_dimension (K : Type) [Field K] (q : ℕ)
    (f : I → Fin 2) (a b : I) :
    groupClass f (wireDimension K a b q) = wireDimension K (f a) (f b) q := by
  unfold wireDimension
  rw [groupClass_ofRaw]
  apply ofRaw_eq_iff.mpr
  have h := (Raw.diagonal (Fin 2) K (Fin q)).group_group_equivalent ![a,b] f
  have hp : f ∘ (![a,b] : Fin 2 → I) = ![f a,f b] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hp] using h

private theorem dimension_self (K : Type) [Field K] (q : ℕ) (hq : 0 < q) (a : Fin 2) :
    wireDimension K a a q = 1 := by
  have p : (![a,a] : Fin 2 → Fin 2) = fun _ => a := by
    funext i
    fin_cases i <;> rfl
  unfold wireDimension
  rw [p]
  apply le_antisymm
  · exact ofRaw_le_iff.mpr ((Raw.diagonal (Fin 2) K (Fin q)).group_const_restricts_one a)
  · apply one_le_of_ne_zero
    intro h
    have hh := (ofRaw_eq_zero_iff _).mp h
    have hm : (Raw.diagonal (Fin 2) K (Fin q)).coeff = 0 := by
      by_contra h0
      exact (((Raw.diagonal (Fin 2) K (Fin q)).group_ne_zero_iff (fun _ => a)).mpr h0) hh
    let u : Fin q := ⟨0,hq⟩
    have hf := congrFun hm (fun _ => u)
    change (Raw.diagonal (Fin 2) K (Fin q)).coeff (fun _ => u) = (0:K) at hf
    simpa [Raw.diagonal_coeff_at (K:=K) (0:Fin 2)] using hf

private theorem dimension_fin2 (K : Type) [Field K] (q : ℕ) (hq : 0 < q) (a b : Bool) :
    wireDimension K (boolSite a) (boolSite b) q =
      (q : TensorClass.{0} (Fin 2) K) ^ (if a ≠ b then 1 else 0) := by
  have he : wireDimension K (0:Fin 2) 1 q = (q : TensorClass.{0} (Fin 2) K) := by
    unfold wireDimension
    have hp : (![0,1] : Fin 2 → Fin 2) = id := by
      funext i
      fin_cases i <;> rfl
    rw [hp,ofRaw_eq_iff.mpr ((Raw.diagonal (Fin 2) K (Fin q)).group_id_equivalent)]
    exact ofRaw_diagonal_fin_eq_natCast (Fin 2) K q
  have hs : wireDimension K (1:Fin 2) 0 q = wireDimension K 0 1 q :=
    ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin q) (1:Fin 2) 0)
  cases a <;> cases b <;> simp [boolSite,he,hs,dimension_self K q hq]

theorem group_edgeProduct_cut (K : Type) [Field K] (q : ℕ) (hq : 0 < q)
    (es : List (I × I)) (b : I → Bool) :
    groupClass (boolSite ∘ b) (edgeProduct K q es) =
      (q : TensorClass.{0} (Fin 2) K) ^ cutCount b es := by
  change groupMulHom (boolSite ∘ b) _ = _
  induction es with
  | nil => simp [edgeProduct,cutCount]
  | cons e es ih =>
    simp only [edgeProduct,List.map_cons,List.prod_cons,map_mul,cutCount,List.sum_cons] at *
    rw [show groupMulHom (boolSite ∘ b) (wireDimension K e.1 e.2 q) =
        wireDimension K (boolSite (b e.1)) (boolSite (b e.2)) q from
          group_dimension K q (boolSite ∘ b) _ _,ih,dimension_fin2 K q hq,pow_add]
    rfl

private theorem cutCount_skip_uncut (b : I → Bool) (l r : List (I × I)) (e : I × I)
    (h : b e.1 = b e.2) :
    cutCount b (l ++ e :: r) = cutCount b (l ++ r) := by
  simp [cutCount, crosses, h, List.sum_append]

private theorem split_at_member {A : Type} {x : A} {L : List A} (h : x ∈ L) :
    ∃ a b, L = a ++ x :: b := by
  induction L with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · subst y
      exact ⟨[], ys, rfl⟩
    · obtain ⟨a,b,he⟩ := ih h
      exact ⟨y::a,b,by simp only [List.cons_append, ← he]⟩

def oneEdgeDeletions {A : Type} : List A → List (List A)
  | [] => []
  | e::es => es :: (oneEdgeDeletions es).map (List.cons e)

private theorem oneEdgeDeletions_contains {A : Type} (l r : List A) (e : A) :
    l ++ r ∈ oneEdgeDeletions (l ++ e :: r) := by
  induction l with
  | nil => simp [oneEdgeDeletions]
  | cons a l ih => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)

def deletionDirectSum (K : Type) [Field K] (q : ℕ) (l : List (I × I))
    (deleted : List (List (I × I))) : TensorClass.{0} I K :=
  (deleted.map (edgeProduct K q)).sum

/-- The nontrivial cut flattening of the direct sum dominates that of the
original tensor if the deletions include any edge not crossing the cut.
The same cut-rank map evaluates both sides. -/
theorem deletion_cutRank_dominates (K : Type) [Field K] (q : ℕ) (hq : 0 < q)
    (es : List (I × I)) (deleted : List (List (I × I))) (b : I → Bool)
    (hb : Function.Surjective b)
    (h : ∃ l r e, es = l ++ e :: r ∧ l ++ r ∈ deleted ∧ b e.1 = b e.2) :
    cutRank (fun i => (boolSite ∘ b) i = 0) K (edgeProduct K q es) ≤
      cutRank (fun i => (boolSite ∘ b) i = 0) K (deletionDirectSum K q es deleted) := by
  classical
  obtain ⟨l,r,e,he,hm,hu⟩ := h
  have hb' : Function.Surjective boolSite := by
    intro i
    fin_cases i
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  let : Nonempty {i : Fin 2 // i = 0} := ⟨⟨0,rfl⟩⟩
  let : Nonempty {i : Fin 2 // ¬i = 0} := ⟨⟨1,by decide⟩⟩
  let f := normalizedSpectrum.toRingHom (cutSpectrum.{0} (fun i : Fin 2 => i = 0) K)
  let F := f.comp (groupRingHom (boolSite ∘ b) (hb'.comp hb) (K := K))
  rw [← cutRank_groupClass (boolSite ∘ b) (fun j => j = 0) (edgeProduct K q es),
    ← cutRank_groupClass (boolSite ∘ b) (fun j => j = 0) (deletionDirectSum K q es deleted)]
  suffices hh : F (edgeProduct K q es) ≤ F (deletionDirectSum K q es deleted) by
    change (cutRank (fun j : Fin 2 => j = 0) K _ : ℝ≥0) ≤
      (cutRank (fun j : Fin 2 => j = 0) K _ : ℝ≥0) at hh
    exact_mod_cast hh
  have h₁ : F (edgeProduct K q es) = F (edgeProduct K q (l ++ r)) := by
    change f (groupClass (boolSite ∘ b) _) = f (groupClass (boolSite ∘ b) _)
    rw [group_edgeProduct_cut K q hq,group_edgeProduct_cut K q hq,he,
      cutCount_skip_uncut b l r e hu]
  rw [h₁]
  obtain ⟨L,R,hLR⟩ := split_at_member hm
  rw [deletionDirectSum,hLR,List.map_append,List.sum_append,map_add,List.map_cons,List.sum_cons,map_add]
  exact (le_add_right le_rfl).trans (le_add_left le_rfl)

def cycleEdges (m : ℕ) : List (Fin m × Fin m) :=
  List.ofFn (fun i => (i,finRotate m i))

/-- The flattening comparison in Proposition 7.1 on the actual odd cycle.
Every proper cut can choose its own deleted-edge summand. -/
theorem odd_cycle_deleted_cutRank {m : ℕ} [NeZero m] (hm : Odd m) (K : Type)
    [Field K] (q : ℕ) (hq : 0 < q) (b : Fin m → Bool) (hb : Function.Surjective b) :
    cutRank (fun i => (boolSite ∘ b) i = 0) K (edgeProduct K q (cycleEdges m)) ≤
      cutRank (fun i => (boolSite ∘ b) i = 0) K
        (deletionDirectSum K q (cycleEdges m) (oneEdgeDeletions (cycleEdges m))) := by
  obtain ⟨i,hi⟩ := odd_permutation_has_uncut_edge (by simpa using hm) (finRotate m) b
  let e := (i,finRotate m i)
  have he : e ∈ cycleEdges m := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨l,r,hlr⟩ := split_at_member he
  apply deletion_cutRank_dominates K q hq _ _ b hb
  refine ⟨l,r,e,hlr,?_,hi⟩
  rw [hlr]
  exact oneEdgeDeletions_contains l r e

#print axioms odd_cycle_deleted_cutRank
#print axioms group_edgeProduct_cut
#print axioms deletion_cutRank_dominates
end
end C5Placement
