module

public import ATG.Lower
public import ATG.Upper
public import ATG.RankModel

@[expose] public section

/-!
# Sharp threshold for the first loss of rank

The quantity `(q+b-1)/b` is the ceiling of `q/b` in natural arithmetic.
The theorem asserts a minimum over real matrices and integer wraps, including
attainment in the boundary dimension.
-/

namespace ATG

private theorem normalize_threshold (b t : ℕ) :
    Real.sqrt (↑(↑(min ((2^b)^2) t : ℕ) : ℤ) : ℝ) / ((↑((2 : ℤ)^b)) : ℝ) =
      min 1 (Real.sqrt (t : ℝ) / (2 : ℝ)^b) := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  rw [Int.cast_natCast, Nat.cast_min, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat]
  rw [Real.sqrt_monotone.map_min, Real.sqrt_sq hp.le,
    ← min_div_div_right hp.le, div_self hp.ne']

/-- A lower bound for every rank deficit, in the original real-valued model. -/
theorem rank_loss_bound {n : ℕ} (b q k : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    min 1 (Real.sqrt (↑((q*k+b-1)/b : ℕ) : ℝ) / (2 : ℝ)^b) ≤ error ((2 : ℤ)^q) Z K := by
  have hd : 0 < (2 : ℤ)^b := by positivity
  obtain ⟨A, h, he⟩ := model_rank _ ((2 : ℤ)^q) hd Z K hg
  rw [← normalize_threshold, ← he]
  apply div_le_div_of_nonneg_right _ (Int.cast_pos.mpr hd).le
  exact Real.sqrt_le_sqrt (Int.cast_le.mpr (lower b q k hb A K (by rwa [h])))

/-- The least absolute Frobenius error attainable after wraparound by a
rank-deficient matrix on the binary grid. -/
theorem first_rank_drop {n : ℕ} (b q : ℕ) (hb : 0 < b) (hq : 0 < q)
    (hn : (q+b-1)/b < n) :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank < n ∧ error ((2 : ℤ)^q) Z K = e }
      (min 1 (Real.sqrt (↑((q+b-1)/b : ℕ) : ℝ) / (2 : ℝ)^b)) := by
  have hd : 0 < (2 : ℤ)^b := by positivity
  have hmod : (2 : ℕ)^q ∣ (2^b)^((q+b-1)/b) := by
    rw [← pow_mul]
    apply pow_dvd_pow
    have hdiv := Nat.mod_add_div (q+b-1) b
    have hrem := Nat.mod_lt (q+b-1) hb
    omega
  constructor
  · rw [← normalize_threshold]
    obtain ⟨A, K, hs, he⟩ := attain (2^b) (2^q) _ n (by positivity) hmod hn
    apply (model_iff (n := n) _ _ hd _).mpr
    refine ⟨A, K, ?_, ?_⟩
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
    · rw [he]
  · rintro e ⟨Z, K, hg, hr, rfl⟩
    simpa only [Nat.mul_one] using rank_loss_bound b q 1 hb Z K hg hr

end ATG
