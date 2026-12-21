module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A row-wise determinant bound

Normalize each row and bound the determinant of the resulting Gram matrix using
the elementary inequality λ ≤ exp (λ - 1) on its nonnegative eigenvalues.
-/

open Matrix Finset

namespace ATG

/-- The determinant of a matrix whose rows lie in the closed unit ball has
absolute value at most one. -/
private theorem det_unit {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ i, (∑ j, (X i j)^2) ≤ 1) : |X.det| ≤ 1 := by
  have hG := Matrix.posSemidef_self_mul_conjTranspose X
  have htr : (X * Xᴴ).trace ≤ ∑ _i : Fin n, (1 : ℝ) := by
    rw [Matrix.trace]
    apply Finset.sum_le_sum
    intro i _
    simpa [Matrix.mul_apply, pow_two] using hX i
  let vals := hG.isHermitian.eigenvalues
  have hsum : ∑ i, (vals i - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sub_nonpos]
    rw [hG.isHermitian.trace_eq_sum_eigenvalues] at htr
    exact htr
  have hdet : (X * Xᴴ).det ≤ 1 := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues]
    calc
      _ ≤ ∏ i, Real.exp (vals i - 1) := by
        apply Finset.prod_le_prod₀
        · exact fun i _ => hG.eigenvalues_nonneg i
        · intro i _
          change vals i ≤ Real.exp (vals i - 1)
          simpa only [sub_add_cancel] using Real.add_one_le_exp (vals i - 1)
      _ = Real.exp (∑ i, (vals i - 1)) := (Real.exp_sum _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.mpr hsum
  have hs : X.det * X.det ≤ 1 := by simpa [Matrix.det_mul] using hdet
  rw [abs_le]
  constructor <;> nlinarith

/-- Hadamard's determinant bound with arbitrary nonnegative row norm bounds. -/
theorem det_bound {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hX : ∀ i, (∑ j, (X i j)^2) ≤ (v i)^2) :
    |X.det| ≤ ∏ i, v i := by
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    have hr : ∀ j, X i j = 0 := by
      intro j
      have h := (Finset.single_le_sum (f := fun k => (X i k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans (hX i)
      rw [hi] at h
      nlinarith
    rw [Matrix.det_eq_zero_of_row_eq_zero i hr, abs_zero]
    exact Finset.prod_nonneg fun i _ => hv i
  push Not at hz
  have hp : ∀ i, 0 < v i := fun i => (hv i).lt_of_ne (hz i).symm
  let Y := Matrix.of fun i j => (v i)⁻¹ * X i j
  have hY : ∀ i, (∑ j, (Y i j)^2) ≤ 1 := by
    intro i
    simp only [Y, Matrix.of_apply, mul_pow, ← Finset.mul_sum, inv_pow]
    rw [inv_mul_le_iff₀ (pow_pos (hp i) _), mul_one]
    exact hX i
  have h := det_unit Y hY
  have hvp : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hp i
  dsimp [Y] at h
  rw [Matrix.det_mul_column, Finset.prod_inv_distrib, abs_mul, abs_inv,
    abs_of_pos hvp, inv_mul_le_iff₀ hvp, mul_one] at h
  exact h

end ATG
