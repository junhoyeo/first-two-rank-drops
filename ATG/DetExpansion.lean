module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The first-order expansion of the determinant at a scalar matrix. Each
term left after subtracting the trace contribution has at least two
perturbed rows, so its determinant is bounded by a constant times u².
-/

namespace ATG

open Matrix Finset Equiv

variable {n : ℕ}

private theorem det_linear_term (α : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    detRowAlternating.toMultilinearMap.linearDeriv
      (α • (1 : Matrix (Fin n) (Fin n) ℝ)).row Y.row = α^(n-1) * Y.trace := by
  rw [MultilinearMap.linearDeriv_apply, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((α • (1 : Matrix (Fin n) (Fin n) ℝ)).updateRow i (Y i)).det = α^(n-1) * Y i i
  rw [← Matrix.cramer_transpose_apply, transpose_smul, transpose_one, cramer_smul,
    cramer_one, Fintype.card_fin]
  rfl

private theorem det_mixed_bound (α u : ℝ) (ha : 0 < α) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ i j, |Y i j| ≤ u)
    (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    |(Matrix.of (s.piecewise Y.row (α • (1 : Matrix (Fin n) (Fin n) ℝ)).row)).det| ≤
      (Fintype.card (Perm (Fin n)) : ℝ) * (α+1)^n * u^2 := by
  let X := Matrix.of (s.piecewise Y.row (α • (1 : Matrix (Fin n) (Fin n) ℝ)).row)
  have hb (i j : Fin n) : |X i j| ≤ (α+1) * (if i ∈ s then u else 1) := by
    by_cases hi : i ∈ s
    · simp only [X, of_apply, Finset.piecewise, hi, ite_true, Matrix.row_apply]
      nlinarith [hY i j]
    · simp only [X, of_apply, Finset.piecewise, hi, ite_false, Matrix.row_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split <;> simp [abs_of_pos ha]
      linarith
  change |X.det| ≤ _
  rw [← det_transpose, det_apply', mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [abs_mul, Finset.abs_prod]
  have hsign : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hb i (σ i))).trans
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_ite_mem s (fun _ => u), Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu' hs) (by positivity)

/-- Uniform quadratic remainder at a positive scalar matrix, in the entrywise norm. -/
theorem det_second_order {n : ℕ} (α : ℝ) (ha : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |Y i j| ≤ u) →
        |(α • (1 : Matrix (Fin n) (Fin n) ℝ) + Y).det - α^n -
          α^(n-1) * Y.trace| ≤ K * u^2 := by
  let S := Finset.univ.filter fun s : Finset (Fin n) => 2 ≤ s.card
  let c := (Fintype.card (Perm (Fin n)) : ℝ) * (α+1)^n
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨S.card * c + 1, by positivity, ?_⟩
  intro u hu hu' Y hY
  let D := α • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hD : detRowAlternating.toMultilinearMap D.row = α^n := by
    change D.det = _
    simp [D]
  change |detRowAlternating.toMultilinearMap (D.row + Y.row) - _ - _| ≤ _
  rw [MultilinearMap.map_add_eq_map_add_linearDeriv_add, hD, det_linear_term]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _s ∈ S, c * u^2 := by
      refine Finset.sum_le_sum fun s hs => ?_
      exact det_mixed_bound α u ha hu hu' Y hY s (Finset.mem_filter.mp hs).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, add_mul, one_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)

end ATG
