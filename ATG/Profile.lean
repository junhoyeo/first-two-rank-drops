module

public import ATG.PathRigidity
public import ATG.RankModel
public import ATG.Invertible
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Minimum rank at a prescribed relative error

Below unit absolute error every decoded matrix is nonsingular. Each rank
lost therefore consumes at least `t` integral squared grid steps. If all
the corresponding paths fit, this lower bound on rank is attained.
-/

namespace ATG

private theorem budget_iff (n b t k : ℕ) (hn : 0 < n) (ht : 0 < t)
    (ε : ℝ) (he : 0 ≤ ε) :
    Real.sqrt ((k : ℝ) * t) / (2 : ℝ)^b / Real.sqrt n ≤ ε ↔
      k ≤ ⌊((2 : ℝ)^b)^2 * n * ε^2 / t⌋₊ := by
  have hs : 0 < Real.sqrt n := by positivity
  have hD : 0 < (2 : ℝ)^b := by positivity
  have hE : (ε * Real.sqrt n * (2 : ℝ)^b)^2 = ((2 : ℝ)^b)^2 * n * ε^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [div_le_iff₀ hs, div_le_iff₀ hD, Real.sqrt_le_iff, hE,
    and_iff_right (by positivity), Nat.le_floor_iff (by positivity),
    le_div_iff₀ (by positivity : (0 : ℝ) < t)]

private theorem profile_bound {n : ℕ} (b q t : ℕ) (hb : 0 < b)
    (ht : b*t < b+q) (ht' : 0 < t) (hn : 0 < n)
    (ε : ℝ) (he : 0 ≤ ε) (hu : ε < 1 / Real.sqrt n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (herr : error ((2:ℤ)^q) Z K / Real.sqrt n ≤ ε) :
    n - Z.rank ≤ ⌊((2 : ℝ)^b)^2 * n * ε^2 / t⌋₊ := by
  have hd : 0 < (2 : ℤ)^b := by positivity
  obtain ⟨A, hr, heq⟩ := model_rank _ ((2 : ℤ)^q) hd Z K hg
  have hsmall := (div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt n)).mp
    (herr.trans_lt hu)
  have hdet := det_ne_of_small ((2 : ℤ)^b) A (by
    have h := heq.trans_lt hsmall
    have hd' : (0 : ℝ) < ↑((2 : ℤ)^b) := Int.cast_pos.mpr hd
    rw [div_lt_iff₀ hd', one_mul, Real.sqrt_lt' hd'] at h
    exact_mod_cast h)
  have hlen := (path_rigidity b q (n - Z.rank) t hb ht A K hdet
    (by rw [hr]; exact (Nat.add_sub_of_le Z.rank_le_width).le)).1
  have hlen' : ((n - Z.rank : ℕ) : ℝ) * t ≤ ↑(∑ i, ∑ j, (A i j)^2) := by
    exact_mod_cast hlen
  rw [← budget_iff n b t _ hn ht' ε he]
  apply le_trans _ herr
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← heq, Int.cast_pow, Int.cast_ofNat]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlen') (by positivity)

/-- Exact inverse profile for the relative Frobenius budget `ε`. The number
of paths is the floor of the squared error budget measured in path units. -/
theorem inverse_profile (n b q : ℕ) (hb : 0 < b) (hq : 0 < q)
    (ε : ℝ) (he : 0 ≤ ε) (hu : ε < 1 / Real.sqrt n) :
    let t := (q+b-1)/b
    let j := ⌊((2 : ℝ)^b)^2 * n * ε^2 / t⌋₊
    j * (t+1) ≤ n →
    IsLeast {r : ℕ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank = r ∧ error ((2:ℤ)^q) Z K / Real.sqrt n ≤ ε}
      (n-j) := by
  intro t j hfit
  have hn : 0 < n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hu
    exact (not_lt_of_ge he) hu
  have hdiv := Nat.mod_add_div (q+b-1) b
  have hrem := Nat.mod_lt (q+b-1) hb
  have ht : b*t < b+q := by unfold t; omega
  have hq' : q ≤ b*t := by unfold t; omega
  have ht' : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hq'
    omega
  have hl := profile_bound b q t hb ht ht' hn ε he hu
  constructor
  · obtain ⟨Z, K, hg, hr, herr⟩ := paths_upper b q hq' hfit
    have hz : error ((2:ℤ)^q) Z K / Real.sqrt n ≤ ε := by
      rw [herr, budget_iff n b t j hn ht' ε he]
    have hlow : n - Z.rank ≤ j := hl Z K hg hz
    exact ⟨Z, K, hg, by omega, hz⟩
  · rintro _ ⟨Z, K, hg, rfl, herr⟩
    have hlow : n - Z.rank ≤ j := hl Z K hg herr
    omega

end ATG
