import C5.BinarySurgerySeed

namespace C5CycleSurgery
open scoped BigOperators

variable {F : Type*} [CommRing F]

def binaryRankSecond (p q : Fin 2) (B : BPort) : F :=
  if B=(p,q) then 1 else 0

def binaryRankThird (v : Fin 2 → F) (q : Fin 2) (C : BPort) : F :=
  if C.1=q then v C.2 else 0

def pureTail {n : ℕ} (a : Fin n → BPort → F) (L : Fin n → BPort) : F :=
  ∏ i, a i (L i)

def rest {n : ℕ} (B C : BPort) (L : Fin n → BPort) : Fin (n+2) → BPort :=
  Fin.cons B (Fin.cons C L)

theorem pureTail_rest {n : ℕ} (f g : BPort → F) (a : Fin n → BPort → F)
    (B C : BPort) (L : Fin n → BPort) :
    pureTail (Fin.cons f (Fin.cons g a)) (rest B C L) =
      f B * g C * pureTail a L := by
  simp [pureTail,rest,Fin.prod_univ_succ, mul_assoc]

/-- A decomposition with one identity leading matrix and a finite type of
outer-product leading matrices. All later factors are ordinary pure factors. -/
structure LeadExpansion (R : Type) (n : ℕ) where
  u : R → Fin 2 → F
  v : R → Fin 2 → F
  exceptional : Fin n → BPort → F
  regular : R → Fin n → BPort → F

variable {R : Type} [Fintype R] {n : ℕ}

def LeadExpansion.eval (D : LeadExpansion (F:=F) R n) (A : BPort)
    (L : Fin n → BPort) : F :=
  idLocal F A * pureTail D.exceptional L +
    ∑ j : R, outerLocal (D.u j) (D.v j) A * pureTail (D.regular j) L

/-- The split replaces each regular term by four terms and the exceptional
term by the seven written triangle terms. Only one exceptional term remains. -/
def LeadExpansion.step (D : LeadExpansion (F:=F) R n) :
    LeadExpansion (F:=F) (Sum (Fin 6) (R × (Fin 2 × Fin 2))) (n+2) where
  u := Sum.elim (seedU F) (fun t => D.u t.1)
  v := Sum.elim (seedV F) (fun t p => if p=t.2.1 then 1 else 0)
  exceptional := Fin.cons (idLocal F) (Fin.cons (idLocal F) D.exceptional)
  regular := Sum.elim
    (fun j => Fin.cons (seedSecond F j) (Fin.cons (seedThird F j) D.exceptional))
    (fun t => Fin.cons (binaryRankSecond t.2.1 t.2.2)
      (Fin.cons (binaryRankThird (D.v t.1) t.2.2) (D.regular t.1)))

private theorem split_const_mul (f : BPort → F) (s : F) (A B C : BPort) :
    splitLocal (fun P => f P*s) A B C = splitLocal f A B C * s := by
  unfold splitLocal
  split <;> simp

private theorem split_fintype_sum {J : Type} [Fintype J] (f : J → BPort → F)
    (A B C : BPort) :
    splitLocal (fun P => ∑ j, f j P) A B C = ∑ j, splitLocal (f j) A B C := by
  unfold splitLocal
  split <;> simp

theorem LeadExpansion.step_eval (D : LeadExpansion (F:=F) R n) (A B C : BPort)
    (L : Fin n → BPort) :
    D.step.eval A (rest B C L) = splitLocal (fun P => D.eval P L) A B C := by
  classical
  unfold LeadExpansion.eval
  change _ = splitLocal
    ((fun P => idLocal F P * pureTail D.exceptional L) +
      (fun P => ∑ j : R, outerLocal (D.u j) (D.v j) P * pureTail (D.regular j) L))
    A B C
  rw [split_add,split_const_mul,split_fintype_sum,seed_triangle,add_mul,Fintype.sum_sum_type]
  simp only [LeadExpansion.step,Sum.elim_inl,Sum.elim_inr,pureTail_rest]
  rw [add_assoc]
  congr 1
  · ring
  rw [Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [seed_leading]
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [split_const_mul,split_outer,Finset.sum_mul,Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [← split_leading_factor]
    unfold binaryRankSecond binaryRankThird
    ring

#print axioms LeadExpansion.step_eval
end C5CycleSurgery
