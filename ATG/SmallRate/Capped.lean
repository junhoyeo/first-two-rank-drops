module

public import ATG.SmallRate.Assembly

@[expose] public section

/-! The same rate is valid with the cap: outside the strip all errors
are exactly one, including at the boundary. -/

namespace ATG.SmallRate
open Filter Topology Asymptotics

theorem capped_rate {n : ℕ} (r : ℕ) (hn : 0 < n) (α : ℝ)
    (ha : 1 ≤ α) (hpow : α^n = (2:ℝ)^r) (hf : Factors n r α) (hp : Perturb n) :
    (fun b : ℕ => first_error n b (b*(n-1)+r)^2 - min 1 ((n:ℝ) * (α-1)^2))
      =O[atTop] (fun b : ℕ => (Real.sqrt ((2:ℝ)^b))⁻¹) := by
  have hs : (Real.sqrt n * (α-1))^2 = (n:ℝ) * (α-1)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases le_total (Real.sqrt n * (α-1)) 1 with h | h
  · have hcut : (n:ℝ) * (α-1)^2 ≤ 1 := by
      rw [← hs]
      exact pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ha)) h
    rw [min_eq_right hcut]
    exact rate r hn α ha hpow h hf hp
  · have hcut : 1 ≤ (n:ℝ) * (α-1)^2 := by
      rw [← hs]
      exact one_le_pow₀ h
    rw [min_eq_left hcut]
    apply IsBigO.of_bound 0
    apply Eventually.of_forall
    intro b
    have hleast := first_error_isLeast b (b*(n-1)+r) hn
    obtain ⟨Z,K,hg,hr,herr⟩ := hleast.1
    have hlo := (small_error_lower b r hn α ha hpow Z K hg hr).trans_eq herr
    rw [min_eq_left h] at hlo
    have he := le_antisymm (hleast.2 (small_delete b _ hn)) hlo
    simp [he]

end ATG.SmallRate

