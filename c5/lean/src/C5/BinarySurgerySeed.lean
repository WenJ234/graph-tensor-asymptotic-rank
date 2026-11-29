import C5.GeneralSurgeryPath
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace C5CycleSurgery

abbrev BPort := Port 2

def basis (F : Type*) [Ring F] (i j : Fin 2) (P : BPort) : F :=
  if P = (i,j) then 1 else 0

def idLocal (F : Type*) [Ring F] (P : BPort) : F :=
  if P.1 = P.2 then 1 else 0

variable (F : Type*) [Ring F]

private def a := basis F 0 0
private def b := basis F 0 1
private def c := basis F 1 0
private def h := basis F 1 1

-- The six nonidentity rows of the table in §6.1, in manuscript order.
def seedFirst : Fin 6 → BPort → F := ![
  c F+h F, a F, h F, a F+b F, c F-a F, b F-h F]

def seedSecond : Fin 6 → BPort → F := ![
  a F, b F-h F, c F-a F, h F, a F+b F, c F+h F]

def seedThird : Fin 6 → BPort → F := ![
  b F-h F, c F+h F, a F+b F, c F-a F, h F, a F]

private def v0 : Fin 2 → F := ![1,0]
private def v1 : Fin 2 → F := ![0,1]
private def vP : Fin 2 → F := ![1,1]
private def vM : Fin 2 → F := ![1,-1]
private def vN : Fin 2 → F := ![-1,1]

def seedU : Fin 6 → Fin 2 → F := ![
  v1 F,v0 F,v1 F,v0 F,vN F,vM F]

def seedV : Fin 6 → Fin 2 → F := ![
  vP F,v0 F,v1 F,vP F,v0 F,v1 F]

theorem seed_leading (j : Fin 6) (P : BPort) :
    seedFirst F j P = outerLocal (seedU F j) (seedV F j) P := by
  obtain ⟨x,y⟩ := P
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [seedFirst,seedU,seedV,v0,v1,vN,vM,vP,a,b,c,h,basis,outerLocal,
      Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem seed_triangle (A B C : BPort) :
    splitLocal (idLocal F) A B C =
      idLocal F A * idLocal F B * idLocal F C +
        ∑ j : Fin 6, seedFirst F j A * seedSecond F j B * seedThird F j C := by
  obtain ⟨a0,a1⟩ := A
  obtain ⟨b0,b1⟩ := B
  obtain ⟨c0,c1⟩ := C
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    fin_cases c0 <;> fin_cases c1 <;>
    norm_num [Fin.sum_univ_succ,splitLocal,idLocal,seedFirst,seedSecond,seedThird,
      a,b,c,h,basis,Matrix.cons_val_zero,Matrix.cons_val_succ]

#print axioms seed_leading
#print axioms seed_triangle
end C5CycleSurgery
