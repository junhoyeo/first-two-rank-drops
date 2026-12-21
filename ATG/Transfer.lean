module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
Cancellation of odd row factors preserves divisibility by powers of two.
-/

namespace ATG

/-- Remove odd row factors from a determinant divisibility bound. -/
theorem det_dvd_of_rows {n : ℕ} (p : ℕ) (C X : Matrix (Fin n) (Fin n) ℤ)
    (w : Fin n → ℤ) (hw : ∀ i, w i = 1 ∨ Odd (w i))
    (hrow : ∀ i j, C i j = w i * X i j)
    (hmod : (2 : ℤ)^p ∣ C.det) : (2 : ℤ)^p ∣ X.det := by
  have hcop : IsCoprime ((2 : ℤ)^p) (∏ i, w i) := by
    apply IsCoprime.pow_left
    refine IsCoprime.prod_right fun i _ => ?_
    rcases hw i with hi | hi
    · rw [hi]
      exact isCoprime_one_right
    · exact hi.isCoprime_two.symm
  have heq : C = Matrix.of (fun i j => w i * X i j) := Matrix.ext hrow
  rw [heq, Matrix.det_mul_column] at hmod
  exact hcop.dvd_of_dvd_mul_left hmod

end ATG
