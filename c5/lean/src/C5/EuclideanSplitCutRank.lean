import C5.DeletedCycleCuts

namespace C5Euclidean
open C5Placement WheelVerification
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators NNReal
noncomputable section

def separatedPath : List (Fin 5 × Fin 5) := [(2,3),(3,4),(4,0)]
def pathAlternating (i : Fin 5) : Bool := decide (i = 0 ∨ i = 3)

private theorem pathAlternating_surj : Function.Surjective pathAlternating := by
  intro b
  cases b
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩

private theorem boolSite_surj : Function.Surjective boolSite := by
  intro i
  fin_cases i
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

/-- The actual 2–3–4–0 path has alternating cut rank n³. A
decomposition whose branches group to matrices of ranks r_i must
therefore have total rank at least n³, as in equation (14). The
restriction assumption is the usual direct-sum relaxation of an
ordinary sum with common physical modes. -/
theorem separatedPath_cut_bound (K : Type) [Field K] (n : ℕ) (hn : 0 < n)
    {A : Type} [Fintype A] (T : A → TensorClass.{0} (Fin 5) K) (r : A → ℕ)
    (hD : edgeProduct K n separatedPath ≤ ∑ i, T i)
    (hRank : ∀ i, groupClass (boolSite ∘ pathAlternating) (T i) =
      (r i : TensorClass.{0} (Fin 2) K)) :
    n^3 ≤ ∑ i, r i := by
  let : Nonempty {i : Fin 2 // i = 0} := ⟨⟨0,rfl⟩⟩
  let : Nonempty {i : Fin 2 // ¬i = 0} := ⟨⟨1,by decide⟩⟩
  let F := normalizedSpectrum.toRingHom (cutSpectrum.{0} (fun i : Fin 2 => i = 0) K)
  let G := groupRingHom (boolSite ∘ pathAlternating) (boolSite_surj.comp pathAlternating_surj) (K := K)
  let Q := F.comp G
  have hmon : Monotone Q := fun a b hab =>
    (cutSpectrum (fun i : Fin 2 => i = 0) K).property.2.2.2.2 _ _ (groupClass_mono _ hab)
  have hle := hmon hD
  change F (groupClass (boolSite ∘ pathAlternating) (edgeProduct K n separatedPath)) ≤
    Q (∑ i, T i) at hle
  rw [group_edgeProduct_cut K n hn, show cutCount pathAlternating separatedPath = 3 by decide,
    map_pow,map_natCast, map_sum] at hle
  have hterm (i : A) : Q (T i) = (r i : ℝ≥0) := by
    change F (groupClass (boolSite ∘ pathAlternating) (T i)) = _
    rw [hRank, map_natCast]
  simp only [hterm, ← Nat.cast_pow, ← Nat.cast_sum, Nat.cast_le] at hle
  exact hle

#print axioms separatedPath_cut_bound
end
end C5Euclidean
