module

public import ATG.SecondKernel.Pair
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Integral complementary image

Adding the outer product of the two primitive kernel vectors gives an
invertible matrix. Its adjugate supplies an integral preimage up to a
nonzero scalar, avoiding denominators.
-/

namespace ATG.Second
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem outer_apply {R : Type*} [CommRing R] (u v x : ι → R) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  funext i
  simp only [mulVec_apply_eq_sum, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm]

/-- The rank-one update supplies an invertible representative on the whole space. -/
theorem modified_det (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0) :
    (d • (1: Matrix ι ι ℤ) + A + vecMulVec u v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [add_mulVec, outer_apply] at hk
  have hz := congrArg (fun y => v ⬝ᵥ y) hk
  rw [dotProduct_add, dotProduct_mulVec, hl, zero_dotProduct, zero_add,
    dotProduct_smul, smul_eq_mul, dotProduct_zero] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_right hc
  rw [hzero, zero_smul, add_zero] at hk
  have hv : v ≠ 0 := by intro h; simp [h] at hc
  exact kernel_dot_ne d A hm x v hx hv hl hk hzero

/-- The primitive kernel vector generates the full integral kernel. -/
theorem integral_kernel_line (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u v : ι → ℤ)
    (hu : ∃ a, u ⬝ᵥ a = 1) (hc : v ⬝ᵥ u ≠ 0)
    (hl : v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0)
    (hr : (d • (1: Matrix ι ι ℤ) + A) *ᵥ u = 0) (x : ι → ℤ) :
    (d • (1: Matrix ι ι ℤ) + A) *ᵥ x = 0 ↔ ∃ a : ℤ, x = a • u := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := hu
    have hmul : (v ⬝ᵥ u) • x = (v ⬝ᵥ x) • u := by
      apply Matrix.mulVec_injective_of_det_ne_zero (modified_det d A hm u v hc hl)
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, add_mulVec, hx, add_mulVec, hr,
        zero_add, zero_add, outer_apply, outer_apply, smul_comm]
    have he := congrArg (fun y => y ⬝ᵥ a) hmul
    rw [smul_dotProduct, smul_dotProduct, ha, smul_eq_mul, smul_eq_mul, mul_one] at he
    refine ⟨x ⬝ᵥ a, ?_⟩
    funext i
    apply mul_left_cancel₀ hc
    change (v ⬝ᵥ u) * x i = (v ⬝ᵥ u) * ((x ⬝ᵥ a) * u i)
    rw [← mul_assoc, he]
    exact congrFun hmul i
  · rintro ⟨a,rfl⟩
    rw [Matrix.mulVec_smul, hr, smul_zero]

/-- The saturated image of C in the integral lattice is exactly v-perpendicular. -/
theorem saturated_image (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0)
    (x : ι → ℤ) :
    v ⬝ᵥ x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ ∃ y : ι → ℤ,
      (d • (1: Matrix ι ι ℤ) + A) *ᵥ y = m • x := by
  let C := d • (1: Matrix ι ι ℤ) + A
  let B := C + vecMulVec u v
  constructor
  · intro hx
    let y := B.adjugate *ᵥ x
    have hy : B *ᵥ y = B.det • x := by
      unfold y
      rw [mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, one_mulVec]
    refine ⟨B.det, modified_det d A hm u v hc hl, y, ?_⟩
    change (C + vecMulVec u v) *ᵥ y = B.det • x at hy
    rw [add_mulVec, outer_apply] at hy
    have hz := congrArg (fun z => v ⬝ᵥ z) hy
    have hvl : v ᵥ* C = 0 := hl
    rw [dotProduct_add, dotProduct_mulVec, hvl, zero_dotProduct, zero_add,
      dotProduct_smul, dotProduct_smul, hx, smul_zero, smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hc, zero_smul, add_zero] at hy
    exact hy
  · rintro ⟨m, hm', y, hy⟩
    have hz := congrArg (fun z => v ⬝ᵥ z) hy
    rw [dotProduct_mulVec, hl, zero_dotProduct, dotProduct_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hm'

end ATG.Second
