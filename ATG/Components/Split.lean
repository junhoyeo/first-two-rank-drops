module

public import ATG.Smith.Blocks
public import ATG.Support.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Componentwise inequalities

Simultaneously permuting rows and columns preserves the solution space,
and both the squared error and the binary dimension add over blocks.
Consequently equality in a direct sum forces equality in each summand.
-/

namespace ATG

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Simultaneous reindexing preserves the number of liftable binary directions. -/
theorem smithCount_submatrix_equiv (p : ℕ) (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    smithCount p (A.submatrix e e) = smithCount p A := by
  let E : smithSpace p A ≃ₗ[ZMod 2] smithSpace p (A.submatrix e e) := {
    toFun := fun v => ⟨v.val ∘ e, by
      obtain ⟨x, hx, he⟩ := (mem_smithSpace _ _ _).mp v.property
      refine ⟨x ∘ e, ?_, congrArg (fun w => w ∘ e) he⟩
      intro i
      simpa [Matrix.submatrix_mulVec_equiv, Function.comp_assoc] using hx (e i)⟩
    invFun := fun v => ⟨v.val ∘ e.symm, by
      obtain ⟨x, hx, he⟩ := (mem_smithSpace _ _ _).mp v.property
      refine ⟨x ∘ e.symm, ?_, congrArg (fun w => w ∘ e.symm) he⟩
      intro i
      simpa [Matrix.submatrix_mulVec_equiv] using hx (e.symm i)⟩
    left_inv := fun v => by ext; simp
    right_inv := fun v => by ext; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact E.finrank_eq.symm

namespace Support

variable [DecidableEq ι] [DecidableEq κ]

/-- The two assertions which pass from individual support components to the whole matrix. -/
def Estimate (b q t : ℕ) (A : Matrix ι ι ℤ) : Prop :=
  let h := smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)
  (↑(h*t) : ℤ) ≤ ∑ i, ∑ j, (A i j)^2 ∧
    ((∑ i, ∑ j, (A i j)^2) = (↑(h*t) : ℤ) → ∀ i, (∑ j, (A i j)^2) ≤ 1)

omit [Fintype ι] [Fintype κ] in
theorem shifted_submatrix (d : ℤ) (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    (d • (1 : Matrix ι ι ℤ) + A).submatrix e e =
      d • (1 : Matrix κ κ ℤ) + A.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, e.injective.eq_iff]

omit [Fintype ι] [Fintype κ] in
theorem shifted_blocks (d : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    d • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) + fromBlocks A 0 0 B =
      fromBlocks (d • (1 : Matrix ι ι ℤ) + A) 0 0 (d • (1 : Matrix κ κ ℤ) + B) := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, mul_zero, zero_add]

theorem Estimate.of_submatrix {b q t : ℕ} {A : Matrix ι ι ℤ} (e : κ ≃ ι)
    (h : Estimate b q t (A.submatrix e e)) : Estimate b q t A := by
  have hsum : (∑ i, ∑ j, (A.submatrix e e i j)^2) = ∑ i, ∑ j, (A i j)^2 := by
    simp only [Matrix.submatrix_apply]
    rw [← e.sum_comp (fun i => ∑ j, (A i j)^2)]
    exact Finset.sum_congr rfl fun i _ => e.sum_comp (fun j => (A (e i) j)^2)
  unfold Estimate at h ⊢
  rw [← shifted_submatrix, smithCount_submatrix_equiv, hsum] at h
  refine ⟨h.1, fun he i => ?_⟩
  simpa only [Matrix.submatrix_apply, e.apply_symm_apply,
    e.sum_comp (fun j => (A i j)^2)] using h.2 he (e.symm i)

theorem Estimate.blocks {b q t : ℕ} {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (ha : Estimate b q t A) (hb : Estimate b q t B) :
    Estimate b q t (fromBlocks A 0 0 B) := by
  unfold Estimate at ha hb ⊢
  simp only [shifted_blocks, smithCount_fromBlocks, Nat.add_mul, Nat.cast_add,
    Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero, zero_add]
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  refine ⟨add_le_add ha hb, ?_⟩
  intro h i
  cases i with
  | inl i => simpa using ea (by omega) i
  | inr i => simpa using eb (by omega) i

end Support
end ATG
