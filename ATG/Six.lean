module

public import ATG.Model
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The upper witness in dimension six

The first two rows of each scaled block are independent of the other block.
The third row is -16 times its first row minus 4 times its second row.
The factorization below makes the rank bound explicit.
-/

namespace ATG

/-- Two disjoint chains yield a rank-at-most-four raw matrix at absolute
Frobenius distance 1/2 from the identity after wrapping modulo eight. -/
theorem six_upper :
    ∃ Z : Matrix (Fin 6) (Fin 6) ℝ, ∃ K : Matrix (Fin 6) (Fin 6) ℤ,
      Grid 4 Z ∧ Z.rank ≤ 4 ∧ error 8 Z K = (1 : ℝ) / 2 := by
  let L : Matrix (Fin 6) (Fin 4) ℤ :=
    !![  1,  0,   0,  0;
         0,  1,   0,  0;
       -16, -4,   0,  0;
         0,  0,   1,  0;
         0,  0,   0,  1;
         0,  0, -16, -4]
  let R : Matrix (Fin 4) (Fin 6) ℤ :=
    !![4, -1,  0, 0,  0,  0;
       0,  4, -1, 0,  0,  0;
       0,  0,  0, 4, -1,  0;
       0,  0,  0, 0,  4, -1]
  let A : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, -1,  0, 0,  0,  0;
       0,  0, -1, 0,  0,  0;
       0,  0,  0, 0,  0,  0;
       0,  0,  0, 0, -1,  0;
       0,  0,  0, 0,  0, -1;
       0,  0,  0, 0,  0,  0]
  let K : Matrix (Fin 6) (Fin 6) ℤ :=
    !![ 0, 0, 0,  0, 0, 0;
        0, 0, 0,  0, 0, 0;
       -2, 0, 0,  0, 0, 0;
        0, 0, 0,  0, 0, 0;
        0, 0, 0,  0, 0, 0;
        0, 0, 0, -2, 0, 0]
  have hmat : L * R = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) + A +
      ((4 : ℤ) * 8) • K := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, L, R, A, K]
  have herr : (∑ i, ∑ j, (A i j)^2) = 4 := by
    norm_num [A, Fin.sum_univ_succ]
  let Z : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => ((L * R) i j : ℝ) / 4
  have hz (i j : Fin 6) : ((4 : ℤ) : ℝ) * Z i j = ((L * R) i j : ℝ) := by
    simp only [Z, Matrix.of_apply, Int.cast_ofNat]
    ring
  refine ⟨Z, K, fun i j => ⟨(L * R) i j, hz i j⟩, ?_, ?_⟩
  · have hZ : (((4 : ℤ) : ℝ) • Z) = (L * R).map (Int.castRingHom ℝ) := Matrix.ext hz
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors Z
      (mem_nonZeroDivisors_of_ne_zero (show ((4 : ℤ) : ℝ) ≠ 0 by norm_num)), hZ,
      Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · rw [hmat] at hz
    rw [scaled_error (d := 4) (by norm_num) Z A K hz, herr]
    have hroot : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hroot]

end ATG
