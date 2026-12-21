module

public import ATG.Scale
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Removing the one exceptional kind of row

The row budget is its integral squared error m. For m ≥ 2 the simple bound
d² + 2dm ≤ d^(2m) suffices. For m = 1, a positive diagonal perturbation is
the only exception, and then the row is exactly (d + 1) times a unit row.
This factor is odd, so removing it preserves divisibility by powers of two.
-/

namespace ATG

open Finset Matrix

private theorem growth (d : ℤ) (hd : 2 ≤ d) (m : ℕ) (hm : 2 ≤ m) :
    d^2 + 2*d*(m : ℤ) ≤ d^(2*m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
    have hp : 4 * d^2 ≤ d^4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℤ) ≤ d^2 by nlinarith) (sq_nonneg d)]
    nlinarith
  | succ m hm ih =>
    rw [Nat.cast_succ, Nat.mul_succ, pow_add]
    have hd2 : 2 ≤ d^2 := by nlinarith
    have h0 : 0 ≤ d^(2*m) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hd2 h0, mul_nonneg (show 0 ≤ d by omega)
      (Int.natCast_nonneg m)]

private theorem row_energy {n : ℕ} (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    (∑ j, ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) i j)^2) =
      d^2 + 2*d*A i i + ∑ j, (A i j)^2 := by
  have h (j : Fin n) :
      ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) i j)^2 =
        (if i = j then d^2 + 2*d*A i i else 0) + (A i j)^2 := by
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        ite_eq_right hij, mul_zero, zero_add]
  simp only [h, Finset.sum_add_distrib]
  simp

/-- Each row can be reduced by an odd factor to fit its energy budget. -/
theorem reduce_row {n : ℕ} (d : ℤ) (hd : 2 ≤ d) (hev : Even d)
    (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (m : ℕ)
    (hm : (∑ j, (A i j)^2) = (m : ℤ)) :
    ∃ w : ℤ, ∃ x : Fin n → ℤ, (w = 1 ∨ Odd w) ∧
      (∀ j, scaled d A i j = w * x j) ∧
      (∑ j, (x j)^2) ≤ d^(2*m) + (m : ℤ) := by
  have hai : (A i i)^2 ≤ (m : ℤ) := hm ▸ Finset.single_le_sum
    (f := fun j => (A i j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  by_cases hz : m = 0
  · subst m
    refine ⟨1, (1 : Matrix (Fin n) (Fin n) ℤ) i, .inl rfl, ?_, ?_⟩
    · simp [scaled, hm]
    · simp [Matrix.one_apply, ite_pow]
  have heq (j : Fin n) : scaled d A i j = (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) i j := by
    simp [scaled, hm, hz]
  by_cases hp : m = 1 ∧ A i i = 1
  · obtain ⟨rfl, hdiag⟩ := hp
    have hzero : ∑ j ∈ univ.erase i, (A i j)^2 = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i), hdiag] at hm
      omega
    refine ⟨d+1, (1 : Matrix (Fin n) (Fin n) ℤ) i, .inr (odd_add_one.mpr hev), ?_, ?_⟩
    · intro j
      rw [heq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : j = i
      · subst j
        simp [hdiag]
      · have hj := (Finset.sum_sq_eq_zero_iff _ (A i)).mp hzero j
          (mem_erase.mpr ⟨hij, mem_univ j⟩)
        simp [Ne.symm hij, hj]
    · simp [Matrix.one_apply, ite_pow]
      nlinarith
  refine ⟨1, (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) i, .inl rfl,
    fun j => by rw [heq, one_mul], ?_⟩
  rw [row_energy, hm]
  apply add_le_add_left
  by_cases h1 : m = 1
  · subst m
    have ha : A i i ≠ 1 := fun h => hp ⟨rfl,h⟩
    have hn : A i i ≤ 0 := by
      by_contra! h
      have h2 : 2 ≤ A i i := by omega
      rw [Nat.cast_one] at hai
      nlinarith [sq_nonneg (A i i - 2)]
    norm_num
    nlinarith
  · have ha : A i i ≤ (m : ℤ) := by
      by_cases h : A i i ≤ 0
      · omega
      have h' : 1 ≤ A i i := by omega
      nlinarith
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ha (by omega)) _)
      (growth d hd m (by omega))

end ATG
