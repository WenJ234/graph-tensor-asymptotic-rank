import C5.RootedLevelsCuts

namespace C5GeneralTrees.RootedTreeTable
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [Nonempty I] (T : RootedTreeTable I)

theorem mem_level_meet (a b : I) : T.meet a b ∈ T.levels := by
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩

theorem mem_level_height (a : I) : T.height a ∈ T.levels :=
  T.meet_self a ▸ T.mem_level_meet a a

def levelIndex (s : ℝ) (hs : s ∈ T.levels) : Fin T.levels.card :=
  (T.levels.orderIsoOfFin rfl).symm ⟨s,hs⟩

theorem height_levelIndex (s : ℝ) (hs : s ∈ T.levels) :
    T.levelHeight (T.levelIndex s hs) = s :=
  congrArg Subtype.val ((T.levels.orderIsoOfFin rfl).apply_symm_apply ⟨s,hs⟩)

def labelVertex (a : I) : T.LevelVertex :=
  let i := T.levelIndex (T.height a) (T.mem_level_height a)
  ⟨i,T.atLevel _ a (by rw [T.height_levelIndex])⟩

theorem descends_label_iff (c : T.LevelVertex) (a : I) :
    T.Descends c (T.labelVertex a) ↔ T.classAt (T.levelHeight c.1) a = some c.2 := by
  classical
  let i := T.levelIndex (T.height a) (T.mem_level_height a)
  have hie : T.levelHeight i = T.height a := T.height_levelIndex _ _
  change (∃ hh : c.1 ≤ i,
      T.parentLevel (T.levelHeight_strict.monotone hh)
        (T.atLevel _ a hie.le) = c.2) ↔ _
  have hidx : c.1 ≤ i ↔ T.levelHeight c.1 ≤ T.height a := by
    rw [← hie,T.levelHeight_strict.le_iff_le]
  constructor
  · rintro ⟨h,hc⟩
    simpa only [classAt,dif_pos (hidx.mp h),T.parent_atLevel,Option.some.injEq] using hc
  · intro hc
    by_cases h : T.levelHeight c.1 ≤ T.height a
    · exact ⟨hidx.mpr h,by simpa only [T.parent_atLevel] using
        (Option.some.inj (by simpa only [classAt,dif_pos h] using hc))⟩
    · simp [classAt,h] at hc

local instance (s : ℝ) : Fintype (T.Level s) := Fintype.ofFinite _

theorem level_separator_count (i : Fin T.levels.card) (a b : I) :
    (∑ c : T.Level (T.levelHeight i),
      if T.Descends ⟨i,c⟩ (T.labelVertex a) = T.Descends ⟨i,c⟩ (T.labelVertex b)
      then (0 : ℝ) else 1) =
    (if T.levelHeight i ≤ T.height a then 1 else 0) +
    (if T.levelHeight i ≤ T.height b then 1 else 0) -
      2 * (if T.levelHeight i ≤ T.meet a b then 1 else 0) := by
  classical
  let s := T.levelHeight i
  simp_rw [T.descends_label_iff]
  rw [level_cut_count]
  have hshared := T.classAt_shared (T.levelHeight i) a b
  rw [T.classAt_isSome] at hshared
  simp only [T.classAt_isSome,hshared]

#print axioms level_separator_count
end
end C5GeneralTrees.RootedTreeTable
