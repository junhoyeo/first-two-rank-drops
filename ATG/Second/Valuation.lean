module

public import ATG.Second.Polynomial

@[expose] public section

/-!
# The two valuation estimates

The inputs here are actual integral polynomial evaluations and finite sums of
complex roots, so cancellation and integer rounding require no spectral facts.
-/

namespace ATG.Second
open Polynomial Real Finset

theorem power_val (b : ℕ) : padicValInt 2 ((2 : ℤ)^b) = b := by
  simp only [padicValInt, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, padicValNat.prime_pow]

theorem neg_power_val (b l : ℕ) : padicValInt 2 ((-(2 : ℤ)^b)^l) = b*l := by
  simp only [padicValInt, Int.natAbs_pow, Int.natAbs_neg, show (2 : ℤ).natAbs = 2 by rfl,
    ← pow_mul, padicValNat.prime_pow]

theorem val_of_dvd {n : ℕ} {a : ℤ} (ha : a ≠ 0) (hd : (2 : ℤ)^n ∣ a) :
    n ≤ padicValInt 2 a := by
  exact ((padicValInt_dvd_iff (p := 2) n a).mp hd).resolve_left ha

theorem val_le_log {a : ℤ} (ha : a ≠ 0) :
    (padicValInt 2 a : ℝ) * log 2 ≤ log |(a : ℝ)| :=
  dvd_log_bound ha (padicValInt_dvd (p := 2) a)

/-- Increasing the valuation by even one bit would violate the strict bound. -/
theorem val_of_log {a : ℤ} {b j δ : ℕ} (ha : a ≠ 0)
    (h : log |(a : ℝ)| < (j : ℝ)*log ((2 : ℝ)^b) +
      (δ : ℝ)*log ((2 : ℝ)^b) + log 2) :
    padicValInt 2 a ≤ b*(j+δ) := by
  rw [log_pow] at h
  by_contra! hlt
  have hv : ((b*(j+δ)+1 : ℕ) : ℝ) ≤ (padicValInt 2 a : ℝ) := by
    exact_mod_cast hlt
  push_cast at hv
  have ht := mul_le_mul_of_nonneg_right hv (log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith only [h, ht, val_le_log ha]

theorem factor_val (b l z : ℕ) (hb : 0 < b) (f : ℤ[X])
    (hf : f.eval (-(2 : ℤ)^b) ≠ 0) :
    padicValInt 2 ((X^l * ((X-1)^z*f)).eval (-(2 : ℤ)^b)) =
      b*l + padicValInt 2 (f.eval (-(2 : ℤ)^b)) := by
  have h₂ : (2 : ℤ) ∣ 2^b := dvd_pow_self _ hb.ne'
  have hn : ¬(2 : ℤ) ∣ (-(2 : ℤ)^b - 1)^z := by
    intro hd
    have h' := Int.prime_two.dvd_of_dvd_pow hd
    have h1 := (dvd_sub_right (dvd_neg.mpr h₂)).mp h'
    omega
  have hn' : (-(2 : ℤ)^b - 1)^z ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hzero : padicValInt 2 ((-(2 : ℤ)^b - 1)^z) = 0 :=
    padicValInt.eq_zero_of_not_dvd hn
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  rw [padicValInt.mul (pow_ne_zero _ (neg_ne_zero.mpr (by positivity))) (mul_ne_zero hn' hf),
    neg_power_val, padicValInt.mul hn' hf, hzero, zero_add]

noncomputable def rootCost (f : ℤ[X]) : ℝ := ∑ i, ‖rootsAt f i‖ ^ 2
noncomputable def rootTrace (f : ℤ[X]) : ℝ := ∑ i, (rootsAt f i).re

/-- The low-energy case of the nonzero-root factor. -/
theorem small_constant (f : ℤ[X]) (hf : f.Monic) (hf0 : f.eval 0 ≠ 0)
    (hs : rootCost f ≤ 3) : |f.eval 0| = 1 := by
  obtain ⟨h0,hp⟩ := pos_products _ (fun _ => norm_nonneg _) hf0 (eval_zero_product f hf)
  have hh := small_product _ h0 hp hs
  rw [← eval_zero_product f hf] at hp hh
  have hu : |f.eval 0| < 2 := by exact_mod_cast hh
  have hl : 1 ≤ |f.eval 0| := by exact_mod_cast hp
  omega

theorem factor_valuation_bound {b S δ : ℕ} (hb : 0 < b)
    (hs : S < (2^b)^2) (f : ℤ[X]) (hf : f.Monic)
    (hf0 : f.eval 0 ≠ 0) (hf1 : f.eval 1 ≠ 0)
    (hn : f.eval (-(2 : ℤ)^b) ≠ 0) (hcost : rootCost f ≤ S)
    (hzero : δ = 0 → |f.eval 0| = 1)
    (htrace : 3 ≤ b → 0 < δ → rootTrace f ≤ (2 : ℝ)^b + δ +
      4/3 * (4*δ + log ((2 : ℝ)^b)) + 1/3) :
    padicValInt 2 (f.eval (-(2 : ℤ)^b)) ≤ b * (f.natDegree + δ) := by
  by_cases hδ : δ = 0 ∨ b = 1
  · have h : |f.eval 0| = 1 := by
      rcases hδ with hδ | rfl
      · exact hzero hδ
      apply small_constant f hf hf0
      have hh : S ≤ 3 := by norm_num at hs; omega
      exact hcost.trans (by exact_mod_cast hh)
    rw [padicValInt.eq_zero_of_not_dvd (p := 2) (eval_odd f (dvd_pow_self _ hb.ne') h)]
    omega
  obtain ⟨hz,_⟩ := pos_products _ (fun _ => norm_nonneg _) hn
    (eval_negative_product f hf ((2 : ℤ)^b))
  have hdδ : (1 : ℝ) ≤ δ := by exact_mod_cast (show 1 ≤ δ by omega)
  apply val_of_log hn
  rw [eval_negative_product f hf, ← factors_length]
  push_cast at hz ⊢
  by_cases hb2 : b = 2
  · subst b
    have h1 : |((f.eval 1 : ℤ) : ℝ)| = ∏ i, ‖1 - rootsAt f i‖ := by
      simpa using eval_product f hf 1
    obtain ⟨h0,hp⟩ := pos_products _ (fun _ => norm_nonneg _) hf0 (eval_zero_product f hf)
    obtain ⟨h1',hp1⟩ := pos_products _ (fun _ => norm_nonneg _) hf1 h1
    have hS : S ≤ 15 := by norm_num at hs; omega
    norm_num at hz ⊢
    have hq := quarter_roots (rootsAt f) h0 hp h1' hp1 (by simpa using hz)
      (hcost.trans (by exact_mod_cast hS))
    norm_num at hq
    nlinarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hb3 : 3 ≤ b := by omega
  have hd : (8 : ℝ) ≤ 2^b := by
    exact (show (8 : ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hb3)
  have hh := large_roots (rootsAt f) hd hdδ (by simpa using hz)
    (hcost.trans_lt (by exact_mod_cast hs)) (htrace hb3 (by omega))
  simpa using hh

end ATG.Second
