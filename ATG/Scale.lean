module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the grid denominator on unchanged rows

On each zero row of the error, divide the entire row of the raw matrix by
the denominator. The resulting wrap correction is still integral.
-/

namespace ATG

open Matrix Finset

/-- On unchanged rows we can use the identity row instead of its multiple. -/
def scaled {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if (∑ k, (A i k)^2) = 0 then (1 : Matrix (Fin n) (Fin n) ℤ) i j
    else (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) i j

private def restore {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ :=
  if (∑ k, (A i k)^2) = 0 then d else 1

private theorem restore_scaled {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    diagonal (restore d A) * scaled d A = d • (1 : Matrix (Fin n) (Fin n) ℤ) + A := by
  ext i j
  rw [diagonal_mul]
  by_cases hi : (∑ k, (A i k)^2) = 0
  · have hj := (Finset.sum_sq_eq_zero_iff univ (A i)).mp hi j (mem_univ j)
    simp only [restore, scaled, Matrix.of_apply, ite_eq_left hi, Matrix.add_apply, hj,
      add_zero, Matrix.smul_apply, smul_eq_mul]
  · simp only [restore, scaled, Matrix.of_apply, ite_eq_right hi, one_mul]

/-- Restore the original raw lift by left multiplication by a nonsingular
integer matrix. The rescaled lift still has an integral wrap correction. -/
theorem restore_lift {n : ℕ} (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hd : d ≠ 0) :
    ∃ K' D : Matrix (Fin n) (Fin n) ℤ, D.det ≠ 0 ∧
      D * (scaled d A + M • K') = d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K := by
  let K' : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if (∑ k, (A i k)^2) = 0 then K i j else d * K i j
  have hK : diagonal (restore d A) * (M • K') = (d * M) • K := by
    ext i j
    rw [diagonal_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, restore, K', Matrix.of_apply]
    split <;> ring
  have hn : (diagonal (restore d A)).det ≠ 0 := by
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    unfold restore
    split
    · exact hd
    · exact one_ne_zero
  refine ⟨K', diagonal (restore d A), hn, ?_⟩
  rw [Matrix.mul_add, restore_scaled, hK]

/-- A nonsingular decoded matrix remains nonsingular after row rescaling. -/
theorem scaled_ne {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0) :
    (scaled d A).det ≠ 0 := by
  rw [← restore_scaled, det_mul] at h
  exact right_ne_zero_of_mul h

end ATG
