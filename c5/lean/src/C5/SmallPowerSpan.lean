import BorderPowerSpan
import Lemmata.TensorRank.Proof.Growth

/-! Polynomial-size span certificates for spectral-point monotonicity under degeneration. -/
namespace C5Degeneration
open OddCliquePaper
open Lemmata.TensorRank Lemmata.TensorRank.Tensor
open scoped BigOperators Topology
open Filter
noncomputable section

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]

private def expIndex (t : ℕ) (x : ∀ i, Fin t → V i) (a : ∀ i, V i) : Fin (t+1) := by
  classical
  let s : Finset (Fin t) := Finset.univ.filter (fun j => (fun i => x i j) = a)
  have hs : s.card ≤ t := by
    simpa [s] using (Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun j => (fun i => x i j) = a))
  exact ⟨s.card, Nat.lt_succ_of_le hs⟩

private def expPolynomial (t : ℕ) (e : (∀ i, V i) → Fin (t+1)) :
    MvPolynomial (∀ i, V i) F :=
  ∏ a, MvPolynomial.X a ^ (e a).val

private def expReadout (t : ℕ) :
    ((((∀ i, V i) → Fin (t+1)) → F)) →ₗ[F] Tensor F I (fun i => Fin t → V i) where
  toFun c := fun x => c (expIndex t x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem power_eq_expReadout (t : ℕ) (T : Tensor F I V) :
    power T t = expReadout t (fun e => MvPolynomial.eval T (expPolynomial t e)) := by
  classical
  funext x
  change (∏ j : Fin t, T (fun i => x i j)) = MvPolynomial.eval T (expPolynomial t (expIndex t x))
  rw [expPolynomial, MvPolynomial.eval_prod]
  simp only [MvPolynomial.eval_pow, MvPolynomial.eval_X, expIndex]
  rw [← Finset.prod_fiberwise' (s := Finset.univ) (g := fun j : Fin t => (fun i => x i j)) T]
  simp only [Finset.prod_const]


/-- If every polynomial vanishing on S vanishes at T, the t-th power of T
is a linear combination of at most (t+1)^(coordinate dimension) powers from S. -/
theorem small_power_span (t : ℕ) (T : Tensor F I V) (S : Set (Tensor F I V))
    (h : InAffineZariskiClosure S T) :
    ∃ (A : Finset (Tensor F I V)) (c : Tensor F I V → F),
      (∀ Y ∈ A, Y ∈ S) ∧ A.card ≤ (t+1)^Fintype.card (∀ i, V i) ∧
      power T t = ∑ Y ∈ A, c Y • power Y t := by
  classical
  let M := (∀ i, V i) → Fin (t+1)
  let vec (X : Tensor F I V) : M → F := fun e => MvPolynomial.eval X (expPolynomial t e)
  have hv : vec T ∈ Submodule.span F (vec '' S) :=
    eval_mem_span_of_zariski (expPolynomial (F := F) (V := V) t) _ h
  obtain ⟨d, hd, hs, hsum⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hv
  let L := expReadout (F := F) (V := V) t
  have hp : power T t = ∑ y ∈ d.support, d y • L y := by
    rw [power_eq_expReadout]
    change L (vec T) = _
    rw [← hsum]
    simp only [Finsupp.sum, map_sum, map_smul]
  let pre : {y // y ∈ d.support} → Tensor F I V := fun y => (hs y.2).choose
  have hpre (y : {y // y ∈ d.support}) : pre y ∈ S ∧ vec (pre y) = y :=
    (hs y.2).choose_spec
  have hinj : Function.Injective pre := by
    intro y z h
    apply Subtype.ext
    rw [← (hpre y).2, ← (hpre z).2, h]
  let e : {y // y ∈ d.support} ↪ Tensor F I V := ⟨pre,hinj⟩
  let A := d.support.attach.map e
  refine ⟨A, (fun Y => d (vec Y)), ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hY
    exact (hpre y).1
  · have hsub := Submodule.finrank_le (Submodule.span F (vec '' S))
    simpa [A,M,Module.finrank_pi] using hd.trans hsub
  · rw [hp]
    simp only [A,Finset.sum_map]
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro y _
    have he : vec (e y) = y := (hpre y).2
    have hL : L y = power (e y) t := by
      rw [power_eq_expReadout]
      change L y = L (vec (e y))
      rw [he]
    rw [hL,he]

theorem le_of_polynomial_power_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a^n ≤ ((n:ℝ)+1)^d * b^n) : a ≤ b := by
  have hl := (tendsto_polynomial_root 1 (by norm_num) d).mul_const b
  have he : a ≤ 1*b := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hh := Real.rpow_le_rpow (pow_nonneg ha n) (h n hn) (by positivity : 0 ≤ ((n:ℝ)⁻¹))
    rw [Real.pow_rpow_inv_natCast ha (Nat.ne_of_gt hn),Real.mul_rpow (by positivity) (pow_nonneg hb n),
      Real.pow_rpow_inv_natCast hb (Nat.ne_of_gt hn)] at hh
    simpa using hh
  simpa using he

#print axioms small_power_span
#print axioms le_of_polynomial_power_le
end
end C5Degeneration
