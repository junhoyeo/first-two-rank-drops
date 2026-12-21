module

public import ATG.Transfer
public import ATG.RankScale
public import ATG.Multiplicity
public import ATG.Rows
public import ATG.DetBound
public import ATG.Exponential
public import ATG.Invertible
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Quantized lower bound

Under subunit error, let m be the number of squared grid steps. A lift of
corank at least k forces a nonzero integer divisible by 2^(qk) to have
absolute value strictly below 2 d^m. Hence b m ≥ qk when d = 2^b.
-/

namespace ATG

private theorem det_lt {n : ℕ} (d : ℤ) (X : Matrix (Fin n) (Fin n) ℤ)
    (m : Fin n → ℕ) (hd : 2 ≤ d) (hm : (↑(∑ i, m i) : ℤ) < d^2)
    (hx : ∀ i, (∑ j, (X i j)^2) ≤ d^(2*m i) + (m i : ℤ)) :
    |X.det| < 2 * d^(∑ i, m i) := by
  let Y := X.map (fun z => (z : ℝ))
  let v := fun i => (d : ℝ)^(m i) * Real.exp ((m i : ℝ) / (2 * (d : ℝ)^2))
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    dsimp [v]
    positivity
  have hy : ∀ i, (∑ j, (Y i j)^2) ≤ (v i)^2 := by
    intro i
    apply le_trans _ (envelope_sq d (m i) hd)
    simp only [Y, Matrix.map_apply]
    exact_mod_cast hx i
  have h := (det_bound Y v hv hy).trans_lt (prod_exp_lt d m hd hm)
  change |(X.map (fun z => (z : ℝ))).det| < _ at h
  rw [← Int.cast_det] at h
  exact_mod_cast h

/-- The dimension-free bound in squared grid units. -/
theorem lower {n : ℕ} (b q k : ℕ) (hb : 0 < b)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hs : (((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      ((2 : ℤ)^b * (2 : ℤ)^q) • K).map (fun z => (z : ℝ))).rank + k ≤ n) :
    (↑(min ((2^b)^2) ((q*k+b-1)/b) : ℕ) : ℤ) ≤ ∑ i, ∑ j, (A i j)^2 := by
  let d := (2 : ℤ)^b
  have hd : 2 ≤ d := by
    simpa using pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (show 1 ≤ b from hb)
  have hev : Even d := even_two.pow_of_ne_zero hb.ne'
  let m := fun i => (∑ j, (A i j)^2).toNat
  have hm (i : Fin n) : (∑ j, (A i j)^2) = (m i : ℤ) :=
    (Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hsum : (∑ i, ∑ j, (A i j)^2) = (↑(∑ i, m i) : ℤ) := by
    simp only [hm, Nat.cast_sum]
  rw [hsum, Int.ofNat_le]
  by_contra! hlt
  obtain ⟨hsmall, hceil⟩ := lt_min_iff.mp hlt
  have hsmall' : (↑(∑ i, m i) : ℤ) < d^2 := by
    dsimp [d]
    exact_mod_cast hsmall
  have hexp : b * (∑ i, m i) + 1 ≤ q*k := by
    have h := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_iff.mpr hceil)
    rw [Nat.mul_comm, Nat.mul_succ] at h
    omega
  obtain ⟨K', hs'⟩ := scale_rows_rank d ((2 : ℤ)^q) A K k hs (by omega)
  have hmod := dvd_pow_rank (scaled d A) K' ((2 : ℤ)^q) k hs'
  rw [← pow_mul] at hmod
  choose w x hw hx hu using fun i => reduce_row d hd hev A i (m i) (hm i)
  let X := Matrix.of x
  have hdiv := det_dvd_of_rows (q*k) (scaled d A) X w hw hx hmod
  have hdet : X.det ≠ 0 := by
    have hsc := scaled_ne d A (det_ne_of_small d A (hsum ▸ hsmall'))
    have heq : scaled d A = Matrix.of (fun i j => w i * X i j) := Matrix.ext hx
    rw [heq, Matrix.det_mul_column] at hsc
    exact right_ne_zero_of_mul hsc
  have hmin : (2 : ℤ)^(q*k) ≤ |X.det| := Int.le_of_dvd (abs_pos.mpr hdet)
    ((dvd_abs _ _).mpr hdiv)
  have hp : 2 * d^(∑ i, m i) ≤ (2 : ℤ)^(q*k) := by
    dsimp [d]
    rw [← pow_mul, mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by decide) hexp
  exact (det_lt d X m hd hsmall' hu).not_ge (hp.trans hmin)

end ATG
