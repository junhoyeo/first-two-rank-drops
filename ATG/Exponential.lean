module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exponential estimates for the row bounds

A row with scaled squared error `m` may spend a factor `exp (m / (2 * d^2))`.
Under the strict unit-error hypothesis all of these factors together cost less than two.
-/

namespace ATG

/-- The product of the exponential factors is strictly below two. -/
theorem prod_exp_lt {n : ℕ} (d : ℤ) (m : Fin n → ℕ) (hd : 2 ≤ d)
    (hm : (↑(∑ i, m i) : ℤ) < d^2) :
    (∏ i, ((d : ℝ)^(m i) * Real.exp ((m i : ℝ) / (2 * (d : ℝ)^2)))) <
      2 * (d : ℝ)^(∑ i, m i) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) := by linarith
  have hm' : (∑ i, (m i : ℝ)) < (d : ℝ)^2 := by exact_mod_cast hm
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum,
    mul_comm 2 ((d : ℝ)^(∑ i, m i))]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ (pow_pos hpos _)
  have hs : (∑ i, (m i : ℝ)) / (2 * (d : ℝ)^2) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine (Real.exp_lt_exp.mpr hs).trans_le ?_
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- A single row's square bound is dominated by its exponential envelope. -/
theorem envelope_sq (d : ℤ) (m : ℕ) (hd : 2 ≤ d) :
    (d : ℝ)^(2*m) + (m : ℝ) ≤
      ((d : ℝ)^m * Real.exp ((m : ℝ) / (2 * (d : ℝ)^2)))^2 := by
  by_cases hm : m = 0
  · simp [hm]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) := by linarith
  have hpow : (d : ℝ)^2 ≤ (d : ℝ)^(2*m) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have heq : (m : ℝ) / (2 * (d : ℝ)^2) + (m : ℝ) / (2 * (d : ℝ)^2) =
      (m : ℝ) / (d : ℝ)^2 := by ring
  rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, sq (Real.exp _), ← Real.exp_add, heq]
  have haux : (m : ℝ) ≤ (d : ℝ)^(2*m) * ((m : ℝ) / (d : ℝ)^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [mul_add, mul_one, add_comm]
  exact add_le_add_left haux _

end ATG
