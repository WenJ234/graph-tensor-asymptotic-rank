import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The normalized rank-nullity step of Shitov's (2,2,m) lower bound,
using the quotient-free argument. -/
namespace C5Shitov
open Module
noncomputable section

variable {F : Type*} [Field F] {m r : ℕ}

abbrev Row (F : Type*) (m : ℕ) := Fin m → F
abbrev Two (F : Type*) (m : ℕ) := Row F m × Row F m
abbrev Factors (F : Type*) (r : ℕ) := Fin r → F

private def top (F : Type*) [Field F] (m : ℕ) : Row F m →ₗ[F] Two F m :=
  { toFun := fun x => (x,0), map_add' := by simp, map_smul' := by simp }
private def bottom (F : Type*) [Field F] (m : ℕ) : Row F m →ₗ[F] Two F m :=
  { toFun := fun x => (0,x), map_add' := by simp, map_smul' := by simp }

theorem normalized_factors_bound
    (B : Two F m →ₗ[F] Factors F r) (W : Factors F r →ₗ[F] Two F m)
    (d e f : Factors F r) (hd : ∀ k, d k ≠ 0)
    (h00 : ∀ x : Two F m, W (d * B x) = (x.1,0))
    (h01 : ∀ x : Two F m, W (e * B x) = (x.2,0))
    (h10 : ∀ x : Two F m, W (f * B x) = (0,x.1)) :
    7*m ≤ 2*r := by
  have hW : Function.Surjective W := by
    intro x
    refine ⟨d * B (x.1,0) + f * B (x.2,0), ?_⟩
    rw [map_add,h00,h10]
    simp
  have hB : Function.Injective B := by
    intro x y h
    apply Prod.ext
    · have hh : (x.1, (0 : Row F m)) = (y.1,0) :=
        (h00 x).symm.trans ((congrArg (fun a => W (d*a)) h).trans (h00 y))
      exact (Prod.mk.inj hh).1
    · have hh : (x.2, (0 : Row F m)) = (y.2,0) :=
        (h01 x).symm.trans ((congrArg (fun a => W (e*a)) h).trans (h01 y))
      exact (Prod.mk.inj hh).1
  let f₀ := (LinearMap.mulLeft F d).comp (B.comp (bottom F m))
  let f₁ := (LinearMap.mulLeft F f).comp (B.comp (bottom F m))
  let g := ((LinearMap.mulLeft F e).comp (B.comp (bottom F m))) -
    ((LinearMap.mulLeft F d).comp (B.comp (top F m)))
  have hf₀ (x : Row F m) : f₀ x = d * B (0,x) := rfl
  have hf₁ (x : Row F m) : f₁ x = f * B (0,x) := rfl
  have hg (x : Row F m) : g x = e * B (0,x) - d * B (x,0) := rfl
  have hf0k (x) : f₀ x ∈ LinearMap.ker W := by rw [LinearMap.mem_ker, hf₀, h00]; rfl
  have hf1k (x) : f₁ x ∈ LinearMap.ker W := by rw [LinearMap.mem_ker, hf₁, h10]; rfl
  have hgk (x) : g x ∈ LinearMap.ker W := by rw [LinearMap.mem_ker, hg, map_sub, h00,h01,sub_self]
  let U := Row F m
  let L₁ : U × (U × U) →ₗ[F] Factors F r :=
    f₁.comp (LinearMap.fst F U (U × U)) +
    f₀.comp ((LinearMap.fst F U U).comp (LinearMap.snd F U (U × U)))
  let L₂ : U × (U × U) →ₗ[F] Factors F r :=
    g.comp (LinearMap.fst F U (U × U)) +
    f₀.comp ((LinearMap.snd F U U).comp (LinearMap.snd F U (U × U)))
  let L := (L₁.codRestrict (LinearMap.ker W) (fun x => (LinearMap.ker W).add_mem (hf1k x.1) (hf0k x.2.1))).prod
    (L₂.codRestrict (LinearMap.ker W) (fun x => (LinearMap.ker W).add_mem (hgk x.1) (hf0k x.2.2)))
  have cancel_d {x y : Factors F r} (h : d*x = d*y) : x = y := by
    funext i
    exact mul_left_cancel₀ (hd i) (congrFun h i)
  have hf0inj : Function.Injective f₀ := by
    intro x y h
    rw [hf₀,hf₀] at h
    exact congrArg Prod.snd (hB (cancel_d h))
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot.mp)
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, v, w⟩ h
    rw [LinearMap.mem_ker] at h
    have ha : f₁ u + f₀ v = 0 := congrArg (fun x : LinearMap.ker W × LinearMap.ker W => x.1.val) h
    have hb : g u + f₀ w = 0 := congrArg (fun x : LinearMap.ker W × LinearMap.ker W => x.2.val) h
    have h₁ : f₁ u = -(f₀ v) := eq_neg_of_add_eq_zero_left ha
    have h₂ : g u = -(f₀ w) := eq_neg_of_add_eq_zero_left hb
    have hrel : d * (f * B (u,0)) = d * (-e * B (0,v) + f * B (0,w)) := by
      funext k
      have h₁k := congrFun h₁ k
      have h₂k := congrFun h₂ k
      rw [hf₁,hf₀] at h₁k
      rw [hg,hf₀] at h₂k
      change f k * B (0,u) k = -(d k * B (0,v) k) at h₁k
      change e k * B (0,u) k - d k * B (u,0) k = -(d k * B (0,w) k) at h₂k
      change d k * (f k * B (u,0) k) =
        d k * (-e k * B (0,v) k + f k * B (0,w) k)
      linear_combination e k * h₁k - f k * h₂k
    have hc := congrArg W (cancel_d hrel)
    rw [neg_mul, map_add, map_neg, h10, h01, h10] at hc
    have hu : u = 0 := by simpa using congrArg Prod.snd hc
    have hv : v = 0 := hf0inj (by simpa [hu] using ha)
    have hw : w = 0 := hf0inj (by simpa [hu] using hb)
    simp [hu,hv,hw]
  have hc := LinearMap.finrank_le_finrank_of_injective hL
  have hw := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hW,finrank_top,finrank_prod,finrank_pi] at hw
  simp only [U, Row, Two, Factors, finrank_prod, finrank_pi, Fintype.card_fin] at hc hw
  omega

#print axioms normalized_factors_bound
end
end C5Shitov
