module

public import ATG.SmallBound.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# First rank loss below the cycle dimension

For `q = b * (n-1) + r`, a singular lift with error below one costs strictly
more than `√n (α-1)` whenever `α > 1` satisfies `α^n = 2^r`. The lower bound
is uniform in `b`. In the excluded region deletion attains the exact value.
-/

namespace ATG

/-- At subunit error the lower estimate is strict: a scalar matrix with
the required determinant cannot belong to the grid. -/
theorem small_error_strict {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (α : ℝ) (hα : 1 < α) (hpow : α^n = (2 : ℝ)^r)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hz : Z.rank < n)
    (he : error ((2 : ℤ)^(b*(n-1)+r)) Z K < 1) :
    Real.sqrt n * (α-1) < error ((2 : ℤ)^(b*(n-1)+r)) Z K := by
  obtain ⟨A, hdet, herr⟩ := small_det_lower b r hn Z K hg hz he
  rw [← herr] at he ⊢
  apply small_grid_strict hn _ (by positivity) A α hα r hpow _ he
  rw [mul_pow, hpow]
  exact_mod_cast hdet

/-- A uniform lower bound, including the case `r = 0`. -/
theorem small_error_lower {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (α : ℝ) (hα : 1 ≤ α) (hpow : α^n = (2 : ℝ)^r)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hz : Z.rank < n) :
    min 1 (Real.sqrt n * (α-1)) ≤ error ((2 : ℤ)^(b*(n-1)+r)) Z K := by
  by_cases he : error ((2 : ℤ)^(b*(n-1)+r)) Z K < 1
  · apply (min_le_right _ _).trans
    rcases hα.eq_or_lt with h | h
    · rw [← h, sub_self, mul_zero]
      exact Real.sqrt_nonneg _
    · exact (small_error_strict b r hn α h hpow Z K hg hz he).le
  · exact (min_le_left _ _).trans (le_of_not_gt he)

/-- The determinant growth obstruction, in a form requiring no choice of root. -/
theorem small_power_bound {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hz : Z.rank < n)
    (he : error ((2 : ℤ)^(b*(n-1)+r)) Z K < 1) :
    (2 : ℝ)^r ≤ (1 + error ((2 : ℤ)^(b*(n-1)+r)) Z K / Real.sqrt n)^n := by
  let α := ((2 : ℝ)^r) ^ ((n : ℝ)⁻¹)
  have hp : α^n = (2 : ℝ)^r := Real.rpow_inv_natCast_pow (by positivity) hn.ne'
  have ha : 1 ≤ α := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have h := small_error_lower b r hn α ha hp Z K hg hz
  have hl := (min_le_iff.mp h).resolve_left he.not_ge
  have hs : 0 < Real.sqrt n := by positivity
  rw [← hp]
  apply pow_le_pow_left₀ (zero_le_one.trans ha)
  rw [← sub_le_iff_le_add', le_div_iff₀ hs, mul_comm]
  exact hl

/-- Deleting a diagonal entry realizes unit error, with zero wrap. -/
theorem small_delete {n : ℕ} (b q : ℕ) (hn : 0 < n) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank < n ∧ error ((2 : ℤ)^q) Z K = 1 := by
  let d := (2 : ℤ)^b
  let o : Fin n := ⟨0, hn⟩
  have hd : 0 < d := by dsimp [d]; positivity
  apply (model_iff (n := n) _ _ hd _).mpr
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if i = o then (if j = o then -d else 0) else 0
  refine ⟨A, 0, Matrix.det_eq_zero_of_row_eq_zero o ?_, ?_⟩
  · intro j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.zero_apply, mul_zero, add_zero]
    by_cases h : j = o
    · subst j
      simp [A]
    · simp [A, h, Ne.symm h]
  · have he : (∑ i, ∑ j, (A i j)^2) = d^2 := by simp [A, ite_pow]
    have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
    rw [he, Int.cast_pow, Real.sqrt_sq hd'.le, div_self hd'.ne']

/-- Exact minimum in the excluded strip, including its boundary. -/
theorem small_exclusion {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (hcut : (1 + 1 / Real.sqrt n)^n ≤ (2 : ℝ)^r) :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank < n ∧ error ((2 : ℤ)^(b*(n-1)+r)) Z K = e } 1 := by
  refine ⟨small_delete b _ hn, ?_⟩
  rintro e ⟨Z, K, hg, hz, rfl⟩
  by_contra! he
  have hp := hcut.trans (small_power_bound b r hn Z K hg hz he)
  have hs : 0 < Real.sqrt n := by positivity
  have h0 : 0 ≤ error ((2 : ℤ)^(b*(n-1)+r)) Z K := Real.sqrt_nonneg _
  exact hp.not_gt (pow_lt_pow_left₀
    (add_lt_add_right (div_lt_div_of_pos_right he hs) _) (by positivity) hn.ne')

open Filter in
/-- The lower half of the limiting formula. The hypothesis only needs to
identify the values of the minima for all sufficiently large `b`. -/
theorem small_liminf {n : ℕ} (r : ℕ) (hn : 0 < n)
    (α : ℝ) (hα : 1 ≤ α) (hpow : α^n = (2 : ℝ)^r) (E : ℕ → ℝ)
    (hE : ∀ᶠ b in atTop, IsLeast { e : ℝ |
      ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
        Grid ((2 : ℤ)^b) Z ∧ Z.rank < n ∧ error ((2 : ℤ)^(b*(n-1)+r)) Z K = e } (E b)) :
    min 1 (Real.sqrt n * (α-1)) ≤ liminf E atTop := by
  have hup : ∀ᶠ b in atTop, E b ≤ 1 :=
    hE.mono fun b hb => hb.2 (small_delete b _ hn)
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hup)
  refine hE.mono fun b hb => ?_
  obtain ⟨Z, K, hg, hz, he⟩ := hb.1
  exact (small_error_lower b r hn α hα hpow Z K hg hz).trans_eq he

end ATG
