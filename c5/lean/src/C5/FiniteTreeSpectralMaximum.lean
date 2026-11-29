import C5.TreeSpectralMaximum

namespace C5GeneralCycles
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open C5GeneralTrees
open scoped BigOperators
noncomputable section

/-- A finite collection of labeled distances is represented by actual
path lengths in a nonnegatively weighted finite tree. Internal,
repeated, and zero-distance labels need not be distinct. -/
def HasFiniteTreePathLengths {I : Type} (d : I → I → ℝ) : Prop :=
  ∃ (V : Type) (ft : Fintype V) (de : DecidableEq V)
    (G : SimpleGraph V) (hG : G.IsTree) (ef : Fintype G.edgeSet)
    (p : I → V) (w : G.edgeSet → ℝ),
    letI := ft
    letI := de
    letI := ef
    (∀ e, 0 ≤ w e) ∧
    ∀ i j, finiteTreePathDistance G hG w (p i) (p j) = d i j

theorem four_point_has_finite_tree_path_lengths {I : Type} [Fintype I] [Nonempty I]
    (d : I → I → ℝ) (r : I)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (ht : ∀ i j l, d i l ≤ d i j+d j l)
    (hf : ∀ i j l, d r j + d i l ≤ max (d r i+d j l) (d r l+d i j)) :
    HasFiniteTreePathLengths d := by
  let T := RootedTreeTable.ofFourPoint d r hn hs hz ht hf
  letI : DecidableEq T.LevelVertex := RootedTreeTable.levelVertexDecEq T
  letI : Fintype (T.levelGraph r).edgeSet := RootedTreeTable.levelEdgesFintype T r
  refine ⟨T.LevelVertex,inferInstance,inferInstance,T.levelGraph r,
    T.levels_parent_graph_isTree r,inferInstance,T.labelVertex,T.levelEdgeWeights r,
    T.levelEdgeWeights_nonneg r,?_⟩
  intro i j
  rw [T.path_distance_recovers_table r i j]
  change d r i + d r j - 2*((d r i + d r j - d i j)/2) = d i j
  ring

/-- Normalizing Zhou's quadratic inequality by a probability vector
yields the exact copositive estimate used in the centroid argument. -/
theorem normalized_pair_budget {I K : Type} [Fintype I] [Nonempty I] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : (∑ i, p i) = 1) :
    2*(∑ i, ∑ j,p i*p j*rawWireDistance φ 1 i j) ≤ 1 := by
  have H := GraphTensorVerification.spectral_copositive φ p hp
  have h (i j : I) : p i*(1-2*rawWireDistance φ 1 i j)*p j =
      p i*p j-2*(p i*p j*rawWireDistance φ 1 i j) := by ring
  simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum] at H
  have hu : (∑ i, p i * ∑ j, p j) = 1 := by simp only [hn,mul_one]
  rw [hu] at H
  linarith

/-- Theorem 5.1 for actual finite tree path realizations. Realized
distances, not formal cut axioms, occur in the hypotheses. -/
theorem odd_finite_tree_spectral_maximum (K : Type) [Field K] (k : ℕ) :
    IsGreatest
      {s : ℝ | ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin (2*k+3)) K → _ → Prop),
        HasFiniteTreePathLengths (rawWireDistance φ 1) ∧
        s = ∑ i, rawWireDistance φ 1 i (finRotate _ i)}
      ((2*k+2:ℝ)+1/(4*(2*k+1))) := by
  constructor
  · obtain ⟨φ,hfour,hval⟩ := (odd_four_point_spectral_maximum K k).1
    refine ⟨φ,?_,hval⟩
    exact four_point_has_finite_tree_path_lengths (rawWireDistance φ 1) 0
      (fun _ _ => rawLogPrice_nonneg φ zero_le_one _)
      (rawWireDistance_symm φ 1) (rawWireDistance_self φ 1 zero_le_one)
      (rawWireDistance_triangle φ 1 zero_le_one) (hfour 0)
  · rintro s ⟨φ,⟨V,ft,de,G,hG,ef,p,w,hw,hd⟩,rfl⟩
    letI := ft
    letI := de
    letI := ef
    have H := finite_tree_cycle_upper G hG p w (finRotate _) (k+1) (by omega)
      (by simp; omega) hw (by
        intro prob hp hn
        simpa only [hd] using normalized_pair_budget φ prob hp hn)
    simp_rw [hd] at H
    have hv : value ((k+1:ℕ):ℝ) = (2*k+2:ℝ)+1/(4*(2*k+1)) := by
      unfold value
      push_cast
      congr 2 <;> ring
    exact H.trans_eq hv

#print axioms four_point_has_finite_tree_path_lengths
#print axioms odd_finite_tree_spectral_maximum
end
end C5GeneralCycles
