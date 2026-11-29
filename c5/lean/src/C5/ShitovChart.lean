import C5.ShitovGenericPoint
import C5.ShitovNormalized

namespace C5Shitov
noncomputable section
variable {F : Type*} [Field F] [Infinite F] {m r : ℕ}

private def shearIn (t : F) : Two F m →ₗ[F] Two F m :=
  { toFun := fun x => (x.1 - t • x.2, x.2)
    map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]; abel
    map_smul' := by
      intro a x
      apply Prod.ext <;> funext j
      · change a*x.1 j - t*(a*x.2 j) = a*(x.1 j - t*x.2 j)
        ring
      · rfl }
private def shearOut (s : F) : Two F m →ₗ[F] Two F m :=
  { toFun := fun x => (x.1, x.2 - s • x.1)
    map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]; abel
    map_smul' := by
      intro a x
      apply Prod.ext <;> funext j
      · rfl
      · change a*x.2 j - s*(a*x.1 j) = a*(x.2 j - s*x.1 j)
        ring }

theorem arbitrary_factors_bound
    (B : Two F m →ₗ[F] Factors F r) (W : Factors F r →ₗ[F] Two F m)
    (a b c d : Factors F r)
    (hnz : ∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0 ∨ d i ≠ 0)
    (h00 : ∀ x : Two F m, W (a * B x) = (x.1,0))
    (h10 : ∀ x : Two F m, W (b * B x) = (0,x.1))
    (h01 : ∀ x : Two F m, W (c * B x) = (x.2,0))
    (h11 : ∀ x : Two F m, W (d * B x) = (0,x.2)) :
    7*m ≤ 2*r := by
  obtain ⟨s,t,hst⟩ := bilinear_finite_avoid a b c d hnz
  let aa := a + s • b + t • (c + s • d)
  let bb := c + s • d
  let cc := b + t • d
  let B' := B.comp (shearIn t)
  let W' := (shearOut s).comp W
  apply normalized_factors_bound B' W' aa bb cc
  · intro i
    have he : aa i = a i + b i*s + (c i + d i*s)*t := by
      simp only [aa, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact hst i
  · intro x
    let y := shearIn t x
    have he : aa * B y = a * B y + s • (b * B y) + t • (c * B y + s • (d * B y)) := by
      ext i
      simp only [aa, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change shearOut s (W (aa * B y)) = _
    rw [he]
    simp only [map_add,map_smul,h00,h10,h01,h11]
    apply Prod.ext <;> funext j <;>
      simp [shearIn,shearOut,y, smul_eq_mul] <;> ring
  · intro x
    let y := shearIn t x
    have he : bb * B y = c * B y + s • (d * B y) := by
      ext i
      simp only [bb, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change shearOut s (W (bb * B y)) = _
    rw [he,map_add,map_smul,h01,h11]
    apply Prod.ext <;> funext j <;> simp [shearIn,shearOut,y,smul_eq_mul]
  · intro x
    let y := shearIn t x
    have he : cc * B y = b * B y + t • (d * B y) := by
      ext i
      simp only [cc, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change shearOut s (W (cc * B y)) = _
    rw [he,map_add,map_smul,h10,h11]
    apply Prod.ext <;> funext j <;> simp [shearIn,shearOut,y,smul_eq_mul]
#print axioms arbitrary_factors_bound
end
end C5Shitov
