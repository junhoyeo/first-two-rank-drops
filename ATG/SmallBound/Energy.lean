module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Determinant growth and the centered search ball

AM-GM on the eigenvalues of the Gram matrix bounds the squared Frobenius
norm from below. Centering at the corresponding scalar matrix retains the
nonnegative remainder, also giving a criterion for equality.
-/

open Matrix Finset

namespace ATG

/-- If the determinant has magnitude at least `u^n`, the mean squared
singular value is at least `u^2`. No assumption on the dimension is needed. -/
theorem energy_lower {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) (hu : 0 < u) (hdet : u^n ≤ |X.det|) :
    (n : ℝ)*u^2 ≤ ∑ i, ∑ j, (X i j)^2 := by
  have hG := Matrix.posSemidef_self_mul_conjTranspose X
  let vals := hG.isHermitian.eigenvalues
  have htr : ∑ i, vals i = ∑ i, ∑ j, (X i j)^2 := by
    calc
      _ = (X * Xᴴ).trace := hG.isHermitian.trace_eq_sum_eigenvalues.symm
      _ = _ := by simp [Matrix.trace, Matrix.mul_apply, pow_two]
  have hp : (u^2)^n ≤ ∏ i, vals i := by
    calc
      (u^2)^n = (u^n)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ |X.det|^2 := pow_le_pow_left₀ (by positivity) hdet _
      _ = (X * Xᴴ).det := by simp [Matrix.det_mul, pow_two]
      _ = ∏ i, vals i := hG.isHermitian.det_eq_prod_eigenvalues
  have hnorm : 1 ≤ ∏ i, vals i / u^2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (one_le_div (by positivity)).mpr hp
  have he : 1 ≤ Real.exp (∑ i, (vals i / u^2 - 1)) := by
    rw [Real.exp_sum]
    apply hnorm.trans
    apply Finset.prod_le_prod₀
    · exact fun i _ => div_nonneg (hG.eigenvalues_nonneg i) (sq_nonneg _)
    · intro i _
      have hh := Real.add_one_le_exp (vals i / u^2 - 1)
      linarith only [hh]
  rw [Real.one_le_exp_iff, Finset.sum_sub_distrib, sub_nonneg] at he
  simp only [div_eq_mul_inv, ← Finset.sum_mul, htr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  rw [← div_eq_mul_inv] at he
  exact (le_div_iff₀ (by positivity : 0 < u^2)).mp he

/-- The ball around `αd I` that contains all low-cost candidates. -/
theorem centered_bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (d α : ℝ)
    (hd : 0 < d) (hα : 1 ≤ α) (hdet : (α*d)^n ≤ |C.det|) :
    (∑ i, ∑ j, (C i j - α*d*(1 : Matrix (Fin n) (Fin n) ℝ) i j)^2) +
      α*n*d^2*(α-1)^2 ≤
    α * (∑ i, ∑ j, (C i j - d*(1 : Matrix (Fin n) (Fin n) ℝ) i j)^2) := by
  have hα' : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have h := energy_lower C (α*d) (mul_pos hα' hd) hdet
  let I := (1 : Matrix (Fin n) (Fin n) ℝ)
  have hid : ∑ i, ∑ j, (I i j)^2 = (n : ℝ) := by
    simp [I, Matrix.one_apply, ite_pow]
  have hexp : (∑ i, ∑ j, (C i j - α*d*I i j)^2) =
      α * (∑ i, ∑ j, (C i j - d*I i j)^2) -
      (α-1) * (∑ i, ∑ j, (C i j)^2) + (α-1)*α*d^2 * (∑ i, ∑ j, (I i j)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, hid]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hα)]

end ATG
