import C5.EuclideanGaussianApplications
import Mathlib.Tactic.FinCases

namespace C5Euclidean
open OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

noncomputable def maxCutPlacement (i : Fin 5) : ℝ :=
  if i=1 ∨ i=3 then 1 else 0

private theorem placement_pair : placementSites maxCutPlacement = ({0,1} : Finset ℝ) := by
  classical
  ext r
  simp only [placementSites,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [maxCutPlacement]
  · rintro (rfl | rfl)
    · exact ⟨0,by norm_num [maxCutPlacement]⟩
    · exact ⟨1,by norm_num [maxCutPlacement]⟩

private theorem placement_width : placedWidth maxCutPlacement = 1 := by
  have W : placedWidth maxCutPlacement = meanWidth ({0,1} : Finset ℝ) (Finset.insert_nonempty _ _) := by
    unfold placedWidth
    let S : {s : Finset ℝ // s.Nonempty} :=
      ⟨placementSites maxCutPlacement, Finset.univ_nonempty.image _⟩
    let T : {s : Finset ℝ // s.Nonempty} := ⟨{0,1}, Finset.insert_nonempty _ _⟩
    exact congrArg (fun A : {s : Finset ℝ // s.Nonempty} => meanWidth A.val A.property)
      (show S = T from Subtype.ext placement_pair)
  rw [W,meanWidth_pair]
  norm_num [Real.dist_eq]

/-- The explicit two-point placement from §7.1 attains the Euclidean
ceiling of four for the five-cycle. -/
theorem gaussian_five_cycle_attainment :
    let x := maxCutPlacement
    placedWidth x = 1 ∧
      dist (x 0) (x 1)/placedWidth x + dist (x 1) (x 2)/placedWidth x +
      dist (x 2) (x 3)/placedWidth x + dist (x 3) (x 4)/placedWidth x +
      dist (x 4) (x 0)/placedWidth x = 4 := by
  dsimp only
  refine ⟨placement_width,?_⟩
  rw [placement_width]
  norm_num [maxCutPlacement,Real.dist_eq]

#print axioms gaussian_five_cycle_attainment
end C5Euclidean
