import C5.DeletedCycleCuts
import C5.PolygonDegeneration

namespace C5Placement
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open WheelVerification OddCliquePaper
open scoped NNReal
noncomputable section

variable {I K : Type} [Fintype I] [Nonempty I] [Field K]

private theorem edge_product_eval
    (f : normalizedSpectrum ((· ≤ ·) : TensorClass I K → _ → Prop)) (q : ℕ)
    (x : ℝ) (l : List (I × I))
    (h : ∀ e ∈ l, (f.val (wireDimension K e.1 e.2 q):ℝ)=x) :
    (f.val (edgeProduct K q l):ℝ)=x^l.length := by
  induction l with
  | nil =>
    change ((normalizedSpectrum.toRingHom f) 1:ℝ) = _
    simp
  | cons e l ih =>
    change ((normalizedSpectrum.toRingHom f)
      (wireDimension K e.1 e.2 q * edgeProduct K q l):ℝ)=_
    rw [map_mul,NNReal.coe_mul]
    change (f.val (wireDimension K e.1 e.2 q):ℝ) * (f.val (edgeProduct K q l):ℝ) = _
    rw [h e (List.mem_cons_self ..)]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem e ha))]
    rw [List.length_cons,pow_succ,mul_comm]

private theorem deletion_lengths {A : Type} (l : List A) :
    (oneEdgeDeletions l).length = l.length ∧
      ∀ w ∈ oneEdgeDeletions l, w.length+1=l.length ∧ ∀ a ∈ w, a ∈ l := by
  induction l with
  | nil => simp [oneEdgeDeletions]
  | cons a l ih =>
    constructor
    · simp [oneEdgeDeletions,ih.1]
    · intro w hw
      simp only [oneEdgeDeletions,List.mem_cons,List.mem_map] at hw
      rcases hw with rfl | ⟨w,hw,rfl⟩
      · exact ⟨rfl,fun x hx => List.mem_cons_of_mem a hx⟩
      · obtain ⟨hl,hm⟩ := ih.2 w hw
        exact ⟨by simp only [List.length_cons]; omega,fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hm x hx)⟩

private theorem deletion_sum_eval (f : normalizedSpectrum ((· ≤ ·) : TensorClass I K → _ → Prop))
    (q : ℕ) (x : ℝ) (l : List (I × I))
    (h : ∀ e ∈ l, (f.val (wireDimension K e.1 e.2 q):ℝ)=x) :
    (f.val (deletionDirectSum K q l (oneEdgeDeletions l)):ℝ) =
      (l.length:ℝ)*x^(l.length-1) := by
  let d := oneEdgeDeletions l
  have hd : d.length=l.length := (deletion_lengths l).1
  have he (w : List (I × I)) (hw : w ∈ d) :
      (f.val (edgeProduct K q w):ℝ) = x^(l.length-1) := by
    obtain ⟨hh,hm⟩ := (deletion_lengths l).2 w hw
    rw [edge_product_eval f q x w (fun a ha => h a (hm a ha))]
    congr 1
    omega
  let v := x^(l.length-1)
  have calcSum (ws : List (List (I × I)))
      (hv : ∀ w ∈ ws, (f.val (edgeProduct K q w):ℝ)=v) :
      ((normalizedSpectrum.toRingHom f) ((ws.map (edgeProduct K q)).sum):ℝ) =
        (ws.length:ℝ)*v := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,map_add,NNReal.coe_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [show ((normalizedSpectrum.toRingHom f) (edgeProduct K q w):ℝ)=v from hv w (List.mem_cons_self ..)]
      rw [ih (fun a ha => hv a (List.mem_cons_of_mem w ha))]
      ring
  change (((normalizedSpectrum.toRingHom f) ((d.map (edgeProduct K q)).sum)):ℝ)=_
  rw [calcSum d he,hd]

/-- On the actual cyclic tensor and the actual one-edge-deletion
direct sum, equal wire values yield the two normalized prices. -/
theorem odd_polygon_edge_values (f : normalizedSpectrum ((· ≤ ·) : TensorClass I K → _ → Prop))
    (q : ℕ) (hq : 0 < q) (l : List (I × I)) (hl : 0 < l.length)
    (h : ∀ e ∈ l, (f.val (wireDimension K e.1 e.2 q):ℝ)=(q:ℝ)^(2/(l.length:ℝ))) :
    (f.val (edgeProduct K q l):ℝ)=(q:ℝ)^(2:ℝ) ∧
    (f.val (deletionDirectSum K q l (oneEdgeDeletions l)):ℝ)=
      (l.length:ℝ)*(q:ℝ)^(2*((l.length:ℝ)-1)/(l.length:ℝ)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hl' : 0 < (l.length:ℝ) := by exact_mod_cast hl
  rw [edge_product_eval f q _ l h, deletion_sum_eval f q _ l h,
    ← Real.rpow_mul_natCast hq'.le (2/(l.length:ℝ)) l.length,
    ← Real.rpow_mul_natCast hq'.le (2/(l.length:ℝ)) (l.length-1),
    Nat.cast_sub (show 1 ≤ l.length by omega),Nat.cast_one]
  constructor
  · congr 1
    field_simp
  · congr 2
    ring

#print axioms odd_polygon_edge_values
end
end C5Placement
