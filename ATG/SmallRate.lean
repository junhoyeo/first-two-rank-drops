module

public import ATG.SmallRate.Capped
public import ATG.RateFactors
public import ATG.RatePerturb

@[expose] public section

/-!
# Quantitative convergence of the least squared error

The first statement uses a positive real root specified algebraically.
The second also incorporates the region in which deletion is optimal.
-/

namespace ATG
open Filter Asymptotics

/-- The squared error has remainder O(1/√d) inside the strip and on its boundary. -/
theorem small_rate {n : ℕ} (r : ℕ) (hn : 0 < n) (α : ℝ)
    (ha : 1 ≤ α) (hpow : α^n = (2:ℝ)^r) (hcut : Real.sqrt n * (α-1) ≤ 1) :
    (fun b : ℕ => first_error n b (b*(n-1)+r)^2 - n * (α-1)^2)
      =O[atTop] (fun b : ℕ => (Real.sqrt ((2:ℝ)^b))⁻¹) :=
  SmallRate.rate r hn α ha hpow hcut (rate_factors hn r α ha hpow) (rate_perturbation hn)

/-- Capped form, valid without a hypothesis on the location of the boundary. -/
theorem small_rate_capped {n : ℕ} (r : ℕ) (hn : 0 < n) :
    (fun b : ℕ => first_error n b (b*(n-1)+r)^2 -
      min 1 ((n:ℝ) * (((2:ℝ)^r)^((n:ℝ)⁻¹) - 1)^2))
      =O[atTop] (fun b : ℕ => (Real.sqrt ((2:ℝ)^b))⁻¹) := by
  let α := ((2:ℝ)^r)^((n:ℝ)⁻¹)
  have ha : 1 ≤ α := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hpow : α^n = (2:ℝ)^r := Real.rpow_inv_natCast_pow (by positivity) hn.ne'
  exact SmallRate.capped_rate r hn α ha hpow (rate_factors hn r α ha hpow)
    (rate_perturbation hn)

end ATG

