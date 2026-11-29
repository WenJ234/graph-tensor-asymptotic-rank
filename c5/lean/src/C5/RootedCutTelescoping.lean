import C5.RootedTreeLevels

namespace C5GeneralTrees
open scoped BigOperators

/-- Across a single level, a label appears in at most one class. The
two labels contribute two incidences, less twice the common incidence. -/
theorem level_cut_count {C : Type*} [Fintype C] [DecidableEq C] (a b : Option C) :
    (∑ c : C, if (a = some c) = (b = some c) then (0 : ℝ) else 1) =
    (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0) -
      2 * (if a = b ∧ a.isSome then 1 else 0) := by
  classical
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      have h (c : C) : (if ((none : Option C) = some c) = (some y = some c) then (0 : ℝ) else 1) =
          if c = y then 1 else 0 := by by_cases e : c=y <;> first | subst c; simp | simp [e, Ne.symm e]
      simp_rw [h]
      simp
  | some x =>
    cases b with
    | none =>
      have h (c : C) : (if (some x = some c) = ((none : Option C) = some c) then (0 : ℝ) else 1) =
          if c = x then 1 else 0 := by by_cases e : c=x <;> first | subst c; simp | simp [e, Ne.symm e]
      simp_rw [h]
      simp
    | some y =>
      by_cases hxy : x=y
      · subst y; norm_num
      · have h (c : C) : (if (some x = some c) = (some y = some c) then (0 : ℝ) else 1) =
          (if c = x then 1 else 0) + (if c = y then 1 else 0) := by
          by_cases hx : c=x <;> by_cases hy : c=y
          · exact (hxy (hx.symm.trans hy)).elim
          · first | subst c; simp [hxy,Ne.symm hxy] | simp [hx,hy,Ne.symm hx,Ne.symm hy]
          · first | subst c; simp [hxy,Ne.symm hxy] | simp [hx,hy,Ne.symm hx,Ne.symm hy]
          · first | subst c; simp [hxy,Ne.symm hxy] | simp [hx,hy,Ne.symm hx,Ne.symm hy]
        simp_rw [h]
        simp [Finset.sum_add_distrib,hxy]

private theorem sum_level_steps (H : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (H (i+1)-H i)) = H m-H 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- Weight each active positive level by its successive height gap. For a
label or a meeting height in the level set, the active prefix telescopes. -/
theorem active_level_steps (H : ℕ → ℝ) (n s : ℕ)
    (hH : StrictMono H) (hs : s ≤ n) :
    (∑ i ∈ Finset.range n, if H (i+1) ≤ H s then H (i+1)-H i else 0) =
      H s-H 0 := by
  have h (i : ℕ) : H (i+1) ≤ H s ↔ i < s := by
    rw [hH.le_iff_le]
    omega
  simp_rw [h, ← Finset.sum_filter]
  have hset : (Finset.range n).filter (· < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hset,sum_level_steps]

/-- The total distance encoded by the class cuts is the sum of heights
minus twice the height at which the root paths merge. -/
theorem weighted_level_cut_sum (H : ℕ → ℝ) (n a b s : ℕ)
    (hH : StrictMono H) (haz : a ≤ n) (hbz : b ≤ n) (hsz : s ≤ n) :
    let k (i : ℕ) (j : ℕ) : ℝ := if H (i+1) ≤ H j then 1 else 0
    (∑ i ∈ Finset.range n, (H (i+1)-H i) * (k i a+k i b-2*k i s)) =
      H a+H b-2*H s := by
  dsimp only
  have h (j : ℕ) (hj : j≤n) :
      (∑ i ∈ Finset.range n, (H (i+1)-H i)*(if H (i+1)≤H j then 1 else 0)) =
        H j-H 0 := by
    simp_rw [mul_ite,mul_one,mul_zero]
    exact active_level_steps H n j hH hj
  let gap (i : ℕ) := H (i+1)-H i
  let bnd (i j : ℕ) : ℝ := if H (i+1)≤H j then 1 else 0
  change (∑ i ∈ Finset.range n, gap i*(bnd i a+bnd i b-2*bnd i s)) = _
  calc
    _ = ∑ i ∈ Finset.range n, (gap i*bnd i a+gap i*bnd i b-2*(gap i*bnd i s)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      change (∑ i ∈ Finset.range n, gap i*bnd i a) + (∑ i ∈ Finset.range n, gap i*bnd i b) -
        2*(∑ i ∈ Finset.range n, gap i*bnd i s) = _
      rw [show (∑ i ∈ Finset.range n, gap i*bnd i a) = H a-H 0 from h a haz,
        show (∑ i ∈ Finset.range n, gap i*bnd i b) = H b-H 0 from h b hbz,
        show (∑ i ∈ Finset.range n, gap i*bnd i s) = H s-H 0 from h s hsz]
      ring

noncomputable section
namespace RootedTreeTable

variable {I : Type*} (T : RootedTreeTable I)

def classAt (s : ℝ) (i : I) : Option (T.Level s) := by
  classical
  exact if h : s ≤ T.height i then some (T.atLevel s i h) else none

theorem classAt_isSome (s : ℝ) (i : I) :
    (T.classAt s i).isSome = true ↔ s ≤ T.height i := by
  classical
  by_cases h : s ≤ T.height i <;> simp [classAt,h]

theorem classAt_shared (s : ℝ) (a b : I) :
    (T.classAt s a = T.classAt s b ∧ (T.classAt s a).isSome = true) ↔ s ≤ T.meet a b := by
  classical
  constructor
  · rintro ⟨he,ha⟩
    have haa := (T.classAt_isSome s a).mp ha
    have hbb := (T.classAt_isSome s b).mp (he ▸ ha)
    have hEq : T.atLevel s a haa = T.atLevel s b hbb := by
      simpa only [classAt,dif_pos haa,dif_pos hbb,Option.some.injEq] using he
    exact (T.atLevel_eq_iff s a b haa hbb).mp hEq
  · intro h
    have haa := h.trans (T.meet_le_left a b)
    have hbb : s ≤ T.height b := by rw [T.meet_symm a b] at h; exact h.trans (T.meet_le_left b a)
    have H := (T.atLevel_eq_iff s a b haa hbb).mpr h
    simp only [classAt,dif_pos haa,dif_pos hbb,Option.some.injEq,Option.isSome_some,true_and,and_true]
    exact H

#print axioms classAt_shared
end RootedTreeTable
end

#print axioms level_cut_count
#print axioms active_level_steps
#print axioms weighted_level_cut_sum
end C5GeneralTrees
