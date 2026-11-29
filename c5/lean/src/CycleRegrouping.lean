import Lean
namespace C5CycleRegrouping
def successor : Fin 5 → Fin 5 | 0=>1 | 1=>2 | 2=>3 | 3=>4 | 4=>0
def predecessor : Fin 5 → Fin 5 | 0=>4 | 1=>0 | 2=>1 | 3=>2 | 4=>3
private theorem fin5 (i:Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
theorem sp (i:Fin 5) : successor (predecessor i)=i := by
  rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> rfl
theorem ps (i:Fin 5) : predecessor (successor i)=i := by
  rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> rfl
abbrev Ports (L:Type) := Fin 5 → Bool → L
def Consistent {L:Type} (p:Ports L) : Prop := ∀ i, p i true = p (successor i) false
def Realizes {L:Type} (p:Ports L) (e:Fin 5→L) : Prop :=
 ∀ i, p i true=e i ∧ p i false=e (predecessor i)
theorem unique_label {L:Type} (p:Ports L) :
 Consistent p ↔ ∃ e:Fin 5→L, Realizes p e ∧ ∀ u, Realizes p u → u=e := by
  constructor
  · intro h
    refine ⟨fun i=>p i true,?_,?_⟩
    · intro i
      have hp := h (predecessor i)
      rw [sp] at hp
      exact ⟨rfl,hp.symm⟩
    · intro u hu
      funext i
      exact (hu i).1.symm
  · rintro ⟨u,h,_⟩ i
    have p' := (h (successor i)).2
    rw [ps] at p'
    exact (h i).1.trans p'.symm
abbrev Triple (L:Type) := L×L×L
abbrev AB (L:Type) := Triple L × L
def unpack {L:Type} (a b:AB L) (c:L×L) : Ports L
 | 0,false => a.2
 | 0,true => a.1.1
 | 1,false => b.1.1
 | 1,true => b.1.2.1
 | 2,false => a.1.2.1
 | 2,true => a.1.2.2
 | 3,false => b.1.2.2
 | 3,true => b.2
 | 4,false => c.1
 | 4,true => c.2
def pack {L:Type} (p:Ports L) : AB L × AB L × (L×L) :=
 (((p 0 true,p 2 false,p 2 true),p 0 false),((p 1 false,p 1 true,p 3 false),p 3 true),(p 4 false,p 4 true))
theorem unpack_pack {L:Type} (p:Ports L) : unpack (pack p).1 (pack p).2.1 (pack p).2.2 = p := by
  funext i k
  rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> cases k <;> rfl
theorem pack_unpack {L:Type} (a b:AB L) (c:L×L) : pack (unpack a b c)=(a,b,c) := by rfl
def MatrixEntry {L:Type} (a b:AB L) (c:L×L) : Prop := a.1=b.1 ∧ b.2=c.1 ∧ c.2=a.2
theorem grouped_entry {L:Type} (a b:AB L) (c:L×L) :
 Consistent (unpack a b c) ↔ MatrixEntry a b c := by
  constructor
  · intro h
    have e0 : a.1.1 = b.1.1 := h 0
    have e1 : b.1.2.1 = a.1.2.1 := h 1
    have e2 : a.1.2.2 = b.1.2.2 := h 2
    exact ⟨Prod.ext e0 (Prod.ext e1.symm e2),h 3,h 4⟩
  · rintro ⟨ab,bc,ca⟩ i
    rcases fin5 i with rfl|rfl|rfl|rfl|rfl
    · exact congrArg Prod.fst ab
    · exact (congrArg (fun w:Triple L=>w.2.1) ab).symm
    · exact congrArg (fun w:Triple L=>w.2.2) ab
    · exact bc
    · exact ca
theorem grouped_coefficient {L:Type} (a b:AB L) (c:L×L) :
 MatrixEntry a b c ↔ ∃ e:Fin 5→L, Realizes (unpack a b c) e ∧ ∀ u, Realizes (unpack a b c) u → u=e := by
  rw [← grouped_entry]; exact unique_label _
#print axioms grouped_coefficient
end C5CycleRegrouping
