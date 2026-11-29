import Mathlib

namespace C5GeneralTrees

variable {I : Type*}

/-- Finite data provided by a rooted real tree: h is distance to the root
and g is the length of the common initial segment of two root paths. -/
structure RootedTreeTable (I : Type*) where
  height : I → ℝ
  meet : I → I → ℝ
  height_nonneg : ∀ i, 0 ≤ height i
  meet_nonneg : ∀ i j, 0 ≤ meet i j
  meet_le_left : ∀ i j, meet i j ≤ height i
  meet_symm : ∀ i j, meet i j = meet j i
  meet_self : ∀ i, meet i i = height i
  meet_triangle : ∀ i j k, min (meet i j) (meet j k) ≤ meet i k

namespace RootedTreeTable
noncomputable section
variable (T : RootedTreeTable I)

abbrev Active (s : ℝ) := {i : I // s ≤ T.height i}

def levelSetoid (s : ℝ) : Setoid (T.Active s) where
  r i j := s ≤ T.meet i.val j.val
  iseqv :=
    ⟨fun i => by rw [T.meet_self]; exact i.property,
     fun {i j} h => by simpa only [T.meet_symm j.val i.val] using h,
     fun {i j k} hij hjk => (le_min hij hjk).trans (T.meet_triangle _ _ _)⟩

def Level (s : ℝ) := Quotient (T.levelSetoid s)

instance levelFinite [Finite I] (s : ℝ) : Finite (T.Level s) := by
  unfold Level
  infer_instance

def atLevel (s : ℝ) (i : I) (hi : s ≤ T.height i) : T.Level s :=
  Quotient.mk (T.levelSetoid s) ⟨i,hi⟩

theorem atLevel_eq_iff (s : ℝ) (i j : I) (hi : s ≤ T.height i) (hj : s ≤ T.height j) :
    T.atLevel s i hi = T.atLevel s j hj ↔ s ≤ T.meet i j :=
  ⟨@Quotient.exact _ (T.levelSetoid s) ⟨i,hi⟩ ⟨j,hj⟩,
    @Quotient.sound _ (T.levelSetoid s) ⟨i,hi⟩ ⟨j,hj⟩⟩

def parentLevel {s t : ℝ} (hst : s ≤ t) (C : T.Level t) : T.Level s :=
  Quotient.map (fun i : T.Active t => (⟨i.val,hst.trans i.property⟩ : T.Active s))
    (fun _ _ h => hst.trans h) C

theorem parent_atLevel {s t : ℝ} (hst : s ≤ t) (i : I) (hi : t ≤ T.height i) :
    T.parentLevel hst (T.atLevel t i hi) = T.atLevel s i (hst.trans hi) := rfl

theorem parentLevel_comp {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) (C : T.Level u) :
    T.parentLevel hst (T.parentLevel htu C) = T.parentLevel (hst.trans htu) C := by
  induction C using Quotient.ind with | _ i => rfl

theorem levelZero_subsingleton : Subsingleton (T.Level 0) := by
  constructor
  intro a b
  induction a using Quotient.ind with
  | _ i =>
    induction b using Quotient.ind with
    | _ j => exact Quotient.sound (T.meet_nonneg i.val j.val)

theorem meet_is_highest_shared_level (i j : I) :
    let s := T.meet i j
    ∃ hi : s ≤ T.height i, ∃ hj : s ≤ T.height j,
      T.atLevel s i hi = T.atLevel s j hj ∧
      ∀ t (hti : t ≤ T.height i) (htj : t ≤ T.height j),
        T.atLevel t i hti = T.atLevel t j htj → t ≤ s := by
  dsimp only
  refine ⟨T.meet_le_left i j,by rw [T.meet_symm]; exact T.meet_le_left j i,?_⟩
  exact ⟨(T.atLevel_eq_iff _ _ _ _ _).mpr le_rfl,
    fun _ _ _ h => (T.atLevel_eq_iff _ _ _ _ _).mp h⟩

/-- From the metric distance table, the Gromov products form such a table
as soon as the real-tree four-point inequality is supplied. -/
def ofFourPoint (d : I → I → ℝ) (r : I)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j+d j k)
    (hf : ∀ i j k, d r j + d i k ≤ max (d r i+d j k) (d r k+d i j)) :
    RootedTreeTable I where
  height i := d r i
  meet i j := (d r i+d r j-d i j)/2
  height_nonneg := hn r
  meet_nonneg i j := by linarith only [ht i r j, hs i r]
  meet_le_left i j := by linarith only [ht r i j]
  meet_symm i j := by rw [hs i j]; ring
  meet_self i := by rw [hz]; ring
  meet_triangle i j k := by
    have H := hf i j k
    rcases le_total (d r i+d j k) (d r k+d i j) with h | h
    · rw [max_eq_right h] at H
      exact (min_le_left _ _).trans (by linarith only [H])
    · rw [max_eq_left h] at H
      exact (min_le_right _ _).trans (by linarith only [H])

#print axioms atLevel_eq_iff
#print axioms levelZero_subsingleton
#print axioms meet_is_highest_shared_level
#print axioms ofFourPoint
end
end RootedTreeTable
end C5GeneralTrees
