import CycleRegrouping
import RankPowerCore

/-! Tensor powers enlarge the alphabet of the concrete five-cycle coefficient
tensor. This does not use the spectral characterization of asymptotic rank. -/
namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators
noncomputable section

def consistentCoeff {L F : Type} [Zero F] [One F] (p : Ports L) : F :=
  @ite F (Consistent p) (Classical.propDecidable _) 1 0

def concreteCycle (L F : Type) [Fintype L] [Field F] : TensorClass.{0} (Fin 5) F :=
  ofCoeffs (consistentCoeff (L := L) (F := F))

def transposePorts {L : Type} {m : ℕ} :
    (Fin m → Bool → L) ≃ (Bool → Fin m → L) :=
  ⟨fun p i t => p t i, fun p t i => p i t, fun _ => rfl, fun _ => rfl⟩

theorem consistent_transpose {L : Type} {m : ℕ} (p : Fin 5 → Fin m → Bool → L) :
    Consistent (fun i => transposePorts (p i)) ↔ ∀ t, Consistent (fun i => p i t) := by
  change (∀ i, (fun t => p i t true) = (fun t => p (successor i) t false)) ↔ _
  constructor
  · intro h t i
    exact congrFun (h i) t
  · intro h i
    exact funext fun t => h t i

theorem concrete_cycle_power (L F : Type) [Fintype L] [Field F] (m : ℕ) :
    (concreteCycle L F)^m = concreteCycle (Fin m → L) F := by
  classical
  unfold concreteCycle
  rw [← GraphTensorVerification.ofCoeffs_power]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ => transposePorts)
  intro x
  change (∏ t : Fin m, consistentCoeff (F := F) (fun i => x i t)) =
    consistentCoeff (fun i => transposePorts (x i))
  by_cases h : ∀ t, Consistent (fun i => x i t)
  · rw [consistentCoeff, if_pos ((consistent_transpose x).2 h)]
    exact Finset.prod_eq_one fun t _ => if_pos (h t)
  · rw [consistentCoeff, if_neg (fun hc => h ((consistent_transpose x).1 hc))]
    push_neg at h
    obtain ⟨t, ht⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem concrete_cycle_relabel {L M F : Type} [Fintype L] [Fintype M] [Field F]
    (e : L ≃ M) : concreteCycle L F = concreteCycle M F := by
  classical
  unfold concreteCycle
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ => Equiv.piCongrRight fun _ => e)
  intro x
  change consistentCoeff (F := F) x = consistentCoeff (fun i b => e (x i b))
  have h : Consistent (fun i b => e (x i b)) ↔ Consistent x := by
    unfold Consistent
    simp only [e.injective.eq_iff]
  unfold consistentCoeff
  simp only [h]

theorem concrete_cycle_fin_power (q m : ℕ) (F : Type) [Field F] :
    (concreteCycle (Fin q) F)^m = concreteCycle (Fin (q^m)) F := by
  rw [concrete_cycle_power]
  apply concrete_cycle_relabel
  exact Fintype.equivOfCardEq (by simp [Fintype.card_fun])

#print axioms concrete_cycle_fin_power
end
end C5CycleRegrouping
