module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
An integral perturbation of a scalar matrix with squared Frobenius norm
below the squared scale cannot make the determinant vanish.
-/

namespace ATG

/-- Sum the rowwise Cauchy–Schwarz inequalities on an integral kernel vector. -/
theorem det_ne_of_small {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (∑ i, ∑ j, (A i j)^2) < d^2) :
    (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk
  have hpos : 0 < ∑ j, (v j)^2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  apply (mul_lt_mul_of_pos_right h hpos).not_ge
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := congrFun hk i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    Pi.zero_apply] at hi
  rw [← mul_pow, eq_neg_of_add_eq_zero_left hi, neg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v

end ATG
