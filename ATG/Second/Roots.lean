module

public import ATG.Second.Analytic
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Bounds for the roots of an integral factor

The roots are indexed with multiplicity. Integrality enters through
the absolute value of the product at zero, and, for d = 4, at one.
-/

namespace ATG.Second
open Real Finset

/-- A nonzero integral product bounds the count and the sum of the absolute values. -/
theorem product_count {j : ℕ} (z : Fin j → ℝ) (hz : ∀ i, 0 < z i)
    (hp : 1 ≤ ∏ i, z i) : (j : ℝ) ≤ ∑ i, z i ^ 2 := by
  have h := log_nonneg hp
  rw [log_prod (fun i _ => (hz i).ne')] at h
  have hi := sum_le_sum (s := univ) fun (i : Fin j) _ =>
    log_le_sub_one_of_pos (pow_pos (hz i) 2)
  simp only [log_pow, Nat.cast_ofNat, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
  linarith

/-- When S≤3, a nonzero integral constant term must have absolute value one. -/
theorem small_product {j : ℕ} (z : Fin j → ℝ) (hz : ∀ i, 0 < z i)
    (hp : 1 ≤ ∏ i, z i) (hs : ∑ i, z i ^ 2 ≤ 3) : ∏ i, z i < 2 := by
  have hpos : 0 < ∏ i, z i := by linarith
  have hi := sum_le_sum (s := univ) fun (i : Fin j) _ =>
    log_le_sub_one_of_pos (div_pos (pow_pos (hz i) 2) (show (0 : ℝ) < 2 by norm_num))
  have hterm (i : Fin j) :
      log (z i ^ 2 / 2) = 2*log (z i) - log 2 := by
    rw [log_div (by exact (pow_pos (hz i) 2).ne') (by norm_num), log_pow]
    norm_num
  simp only [hterm] at hi
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, div_eq_mul_inv, ← sum_mul] at hi
  by_cases hzero : j = 0
  · subst j; simp
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  apply (log_lt_log_iff hpos (by norm_num : (0 : ℝ) < 2)).mp
  rw [log_prod (fun i _ => (hz i).ne')]
  norm_num at hi
  nlinarith [log_two_gt_d9, log_two_lt_d9]

private theorem add_sq (d : ℝ) (z : ℂ) :
    ‖(d : ℂ) + z‖ ^ 2 = d^2 + 2*d*z.re + ‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem sub_sq (z : ℂ) : ‖1 - z‖ ^ 2 = 1 - 2*z.re + ‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- Tangent inequality for the logarithm, applied at an arbitrary
positive comparison scale c to all the conjugates at once. -/
theorem root_log_tangent {j : ℕ} (z : Fin j → ℂ) (d c : ℝ)
    (hc : 0 < c) (hz : ∀ i, 0 < ‖(d : ℂ) + z i‖) :
    2*log (∏ i, ‖(d : ℂ) + z i‖) - (j : ℝ)*log c ≤
    ((j : ℝ)*d^2 + 2*d*(∑ i, (z i).re) + (∑ i, ‖z i‖^2))/c - j := by
  have hi := sum_le_sum (s := univ) fun (i : Fin j) _ =>
    log_le_sub_one_of_pos (div_pos (pow_pos (hz i) 2) hc)
  have hterm (i : Fin j) :
      log (‖(d : ℂ) + z i‖ ^ 2 / c) = 2*log ‖(d : ℂ) + z i‖ - log c := by
    rw [log_div (pow_pos (hz i) 2).ne' hc.ne', log_pow]
    norm_num
  rw [log_prod (fun i _ => (hz i).ne')]
  simp only [hterm] at hi
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, div_eq_mul_inv, ← sum_mul, add_sq, sum_add_distrib] at hi
  simpa only [div_eq_mul_inv] using hi



/-- The log bound for the exceptional case. -/
theorem root_log_bound_of_count {j : ℕ} (z : Fin j → ℂ) {d S : ℝ} (hd : 0 < d)
    (hj : (j : ℝ) ≤ S)
    (hz : ∀ i, 0 < ‖(d : ℂ) + z i‖) (hs : ∑ i, ‖z i‖ ^ 2 ≤ S) :
    log (∏ i, ‖(d : ℂ) + z i‖) ≤ (j : ℝ)*log d + S/d := by
  have hsum := sum_le_sum (s := univ) fun (i : Fin j) _ =>
    show 2 * ‖z i‖ ≤ ‖z i‖^2 + 1 by nlinarith [sq_nonneg (‖z i‖ - 1)]
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum
  have hnorm : ∑ i, ‖z i‖ ≤ S := by linarith
  have hterm (i : Fin j) : log ‖(d : ℂ) + z i‖ ≤ log d + ‖z i‖*d⁻¹ := by
    have hh := log_le_sub_one_of_pos (div_pos (hz i) hd)
    rw [log_div (hz i).ne' hd.ne'] at hh
    have hq : ‖(d : ℂ) + z i‖ / d ≤ 1 + ‖z i‖ * d⁻¹ := by
      have h := div_le_div_of_nonneg_right (norm_add_le (d : ℂ) (z i)) hd.le
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, add_mul,
        div_eq_mul_inv, mul_inv_cancel₀ hd.ne'] using h
    linarith
  rw [log_prod (fun i _ => (hz i).ne')]
  have h := sum_le_sum (s := univ) (fun (i : Fin j) _ => hterm i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul] at h
  rw [div_eq_mul_inv]
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) _)

/-- At d=4, compare each squared factor with 21. This is the
logarithmic version of padding the product with trivial factors. -/
theorem quarter_roots {j : ℕ} (z : Fin j → ℂ)
    (h0 : ∀ i, 0 < ‖z i‖) (hp : 1 ≤ ∏ i, ‖z i‖)
    (h1 : ∀ i, 0 < ‖1 - z i‖) (hp1 : 1 ≤ ∏ i, ‖1 - z i‖)
    (hz : ∀ i, 0 < ‖((4 : ℝ) : ℂ) + z i‖) (hs : ∑ i, ‖z i‖ ^ 2 ≤ 15) :
    log (∏ i, ‖((4 : ℝ) : ℂ) + z i‖) < (j : ℝ)*log 4 + log 4 + log 2 := by
  have hj := (product_count _ h0 hp).trans hs
  have ht := product_count _ h1 hp1
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum] at ht
  have h := root_log_tangent z 4 21 (by norm_num) hz
  have h21 : log 21 - 2*log 4 ≥ 5/21 := by
    have h' := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21/4^2 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_pow] at h'
    norm_num at h'
    linarith
  have hb : 15*(log 21 - 2*log 4) < 2*(log 4 + log 2) := by
    have hc := log_lt_log (show (0 : ℝ) < 21^15 by positivity)
      (show (21 : ℝ)^15 < (4^2)^15 * (4*2)^2 by norm_num)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
      log_pow, log_mul (by norm_num) (by norm_num)] at hc
    norm_num at hc
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr h21)]

/-- The estimate at d≥8 using the trace estimate on the nontrivial roots. -/
theorem large_roots {j : ℕ} (z : Fin j → ℂ) {d δ : ℝ} (hd : 8 ≤ d) (hδ : 1 ≤ δ)
    (hz : ∀ i, 0 < ‖(d : ℂ) + z i‖) (hs : ∑ i, ‖z i‖ ^ 2 < d^2)
    (ht : ∑ i, (z i).re ≤ d + δ + 4/3*(4*δ + log d) + 1/3) :
    log (∏ i, ‖(d : ℂ) + z i‖) < (j : ℝ)*log d + δ*log d + log 2 := by
  have hd0 : 0 < d := by linarith
  have h := root_log_tangent z d (d^2) (by positivity) hz
  rw [log_pow, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
  push_cast at h
  have hc := large_constant hd hδ
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)] at hc
  apply (mul_lt_mul_iff_left₀ (show (0 : ℝ) < d^2 by positivity)).mp
  have hct := mul_lt_mul_of_pos_right hc hd0
  have htt := mul_le_mul_of_nonneg_right ht hd0.le
  linarith only [hct,htt,h,hs]

end ATG.Second
