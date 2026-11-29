import C5.WireCycleCoordinates
import C5.GroupRankMonotonicity
import OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordWiring

namespace C5CycleRegrouping
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.ChordGraph
open scoped BigOperators
noncomputable section

def c5Relabel : Fin 5 ≃ Fin 5 :=
  ⟨![0,2,4,1,3], ![0,3,1,4,2],
   fun i => by fin_cases i <;> rfl,
   fun i => by fin_cases i <;> rfl⟩

def c5Chords : Fin 5 → Chord 5 :=
  ![edge 0 2 (by decide), edge 2 4 (by decide), edge 1 4 (by decide),
    edge 1 3 (by decide), edge 0 3 (by decide)]

def fiveChordTensor (K : Type) [Field K] : TensorClass.{0} (Fin 5) K :=
  ([edge 0 2 (by decide),edge 1 3 (by decide),edge 2 4 (by decide),
    edge 0 3 (by decide),edge 1 4 (by decide)].map (wire K)).prod

private theorem wire_relabel (K : Type) [Field K] (e : Fin 5) :
    groupClass c5Relabel (ofRaw (orientedWire K e)) = wire K (c5Chords e) := by
  rw [groupClass_ofRaw]
  unfold orientedWire wire
  rw [ofRaw_eq_iff.mpr ((Raw.diagonal (Fin 2) K (Fin 2)).group_group_equivalent
    (endpoints e) c5Relabel)]
  let v : Fin 5 → Fin 2 → Fin 5 := ![![0,2], ![2,4], ![4,1], ![1,3], ![3,0]]
  have hv : (⇑c5Relabel ∘ endpoints e) = v e := by
    funext j
    fin_cases e <;> fin_cases j <;> decide
  rw [hv]
  let z : Fin 5 → Fin 2 → Fin 5 := ![![0,2], ![2,4], ![1,4], ![1,3], ![0,3]]
  have hz : (![ (c5Chords e).val.1, (c5Chords e).val.2 ] : Fin 2 → Fin 5) = z e := by
    funext j
    fin_cases e <;> fin_cases j <;> decide
  rw [hz]
  fin_cases e
  · rfl
  · rfl
  · exact ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) (4 : Fin 5) 1)
  · rfl
  · exact ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) (3 : Fin 5) 0)

theorem relabelled_cycle_equals_chords (K : Type) [Field K] :
    groupClass c5Relabel (concreteCycle (Fin 2) K) = fiveChordTensor K := by
  rw [concrete_equals_wire_product]
  change groupMulHom c5Relabel (∏ e : Fin 5, ofRaw (orientedWire K e)) = _
  rw [map_prod]
  simp_rw [show ∀ e : Fin 5, groupMulHom c5Relabel
    (ofRaw (orientedWire K e)) = wire K (c5Chords e) from wire_relabel K]
  simp [fiveChordTensor, c5Chords, Fin.prod_univ_succ, Fin.prod_univ_zero]
  ac_rfl

theorem undo_cycle_relabel {K : Type} [Field K] (X : TensorClass.{0} (Fin 5) K) :
    groupClass c5Relabel.symm (groupClass c5Relabel X) = X := by
  induction X using Quotient.inductionOn with
  | _ T =>
    change groupClass c5Relabel.symm (groupClass c5Relabel (ofRaw T)) = ofRaw T
    simp only [groupClass_ofRaw]
    apply ofRaw_eq_iff.mpr
    have h : c5Relabel.symm ∘ c5Relabel = id := funext fun i => c5Relabel.symm_apply_apply i
    have hc := T.group_group_equivalent c5Relabel c5Relabel.symm
    rw [h] at hc
    exact ⟨restrict_trans hc.1 T.group_id_equivalent.1,
      restrict_trans T.group_id_equivalent.2 hc.2⟩

theorem asymptoticRank_fiveChordTensor (K : Type) [Field K] :
    SiteTensor.asymptoticRank (fiveChordTensor K) =
    SiteTensor.asymptoticRank (concreteCycle (Fin 2) K) := by
  rw [← relabelled_cycle_equals_chords]
  apply le_antisymm
  · exact C5Certificate.grouped_asymptotic_rank_le c5Relabel c5Relabel.surjective _
  · calc
      SiteTensor.asymptoticRank (concreteCycle (Fin 2) K) =
        SiteTensor.asymptoticRank (groupClass c5Relabel.symm
          (groupClass c5Relabel (concreteCycle (Fin 2) K))) :=
            congrArg SiteTensor.asymptoticRank (undo_cycle_relabel (concreteCycle (Fin 2) K)).symm
      _ ≤ _ := C5Certificate.grouped_asymptotic_rank_le c5Relabel.symm c5Relabel.symm.surjective _

#print axioms asymptoticRank_fiveChordTensor
end
end C5CycleRegrouping
