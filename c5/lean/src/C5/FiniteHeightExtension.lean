import Mathlib

namespace C5GeneralTrees
noncomputable section

/-- Continue a finite strict height chain above its last term. The artificial
tail does not change the heights of any vertex. -/
def extendHeight {n : ℕ} (H : Fin (n+1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i ≤ n then H ⟨i,by omega⟩ else H ⟨n,by omega⟩ + ((i-n : ℕ) : ℝ)

theorem extendHeight_at {n : ℕ} (H : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    extendHeight H i.val = H i := by
  have hi : i.val ≤ n := by have hilt := i.isLt; omega
  simp [extendHeight,hi]

theorem extendHeight_strict {n : ℕ} (H : Fin (n+1) → ℝ) (h : StrictMono H) :
    StrictMono (extendHeight H) := by
  intro i j hij
  by_cases hi : i ≤ n <;> by_cases hj : j ≤ n
  · rw [extendHeight, dif_pos hi, extendHeight, dif_pos hj]
    exact h hij
  · rw [extendHeight, dif_pos hi, extendHeight, dif_neg hj]
    have ha : H ⟨i, by omega⟩ ≤ H ⟨n, by omega⟩ :=
      h.monotone hi
    have hb : (0 : ℝ) < ((j-n : ℕ) : ℝ) := by exact_mod_cast (show 0 < j-n by omega)
    linarith only [ha,hb]
  · omega
  · rw [extendHeight, dif_neg hi, extendHeight, dif_neg hj,add_lt_add_iff_left]
    exact_mod_cast (show i-n < j-n by omega)

#print axioms extendHeight_strict
end
end C5GeneralTrees
