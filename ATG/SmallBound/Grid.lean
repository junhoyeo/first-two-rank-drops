module

public import ATG.SmallBound.Energy
public import ATG.RankModel
public import ATG.Invertible
public import ATG.Multiplicity

@[expose] public section

/-!
# The strict bound on an integer grid

An entry equal to `α d` would be an integer whose nth power is divisible
by `d^n`. This forces the entry itself to be divisible by `d`, which is
impossible for `1 < α < 2`. Thus the centered remainder is strictly positive.
-/

namespace ATG

private theorem no_integer_center {n : ℕ} (hn : 0 < n) (d a : ℤ)
    (hd : 0 < d) (α : ℝ) (hα : 1 < α) (ha : α < 2)
    (r : ℕ) (hpow : α^n = (2 : ℝ)^r) : (a : ℝ) ≠ α*d := by
  intro heq
  have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have ha1 : d < a := by
    have h : (d : ℝ) < a := by rw [heq]; exact lt_mul_of_one_lt_left hd' hα
    exact_mod_cast h
  have ha2 : a < 2*d := by
    have h : (a : ℝ) < 2*d := by rw [heq]; exact mul_lt_mul_of_pos_right ha hd'
    exact_mod_cast h
  have hp : a^n = d^n * (2 : ℤ)^r := by
    have h : (a : ℝ)^n = (d : ℝ)^n * (2 : ℝ)^r := by rw [heq, mul_pow, hpow, mul_comm]
    exact_mod_cast h
  have hdvd : d ∣ a := (Int.pow_dvd_pow_iff hn.ne').mp ⟨_, hp⟩
  have hle := Int.le_of_dvd (sub_pos.mpr ha1) (dvd_sub hdvd (dvd_refl d))
  omega

/-- Strictness of the energy lower bound for integral residuals. -/
theorem small_grid_strict {n : ℕ} (hn : 0 < n) (d : ℤ) (hd : 0 < d)
    (A : Matrix (Fin n) (Fin n) ℤ) (α : ℝ) (hα : 1 < α)
    (r : ℕ) (hpow : α^n = (2 : ℝ)^r)
    (hdet : (α*(d : ℝ))^n ≤
      |(((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det : ℤ) : ℝ)|)
    (he : Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (d : ℝ) < 1) :
    Real.sqrt n * (α-1) < Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (d : ℝ) := by
  let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A
  let X := C.map (fun z => (z : ℝ))
  let I := (1 : Matrix (Fin n) (Fin n) ℝ)
  let m : ℝ := ↑(∑ i, ∑ j, (A i j)^2)
  let L := ∑ i, ∑ j, (X i j - α*(d : ℝ)*I i j)^2
  have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hα' : 0 < α := by linarith
  have heq : (∑ i, ∑ j, (X i j - (d : ℝ)*I i j)^2) = m := by
    have hentry (i j : Fin n) : X i j - (d : ℝ)*I i j = (A i j : ℝ) := by
      simp only [X, C, I, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Matrix.one_apply, apply_ite Int.cast,
        Int.cast_one, Int.cast_zero, add_sub_cancel_left]
    simp only [hentry, m, Int.cast_sum, Int.cast_pow]
  have hdet' : (α*(d : ℝ))^n ≤ |X.det| := by
    dsimp [X]
    rw [← Int.cast_det]
    exact hdet
  have hmain : L + α*n*(d : ℝ)^2*(α-1)^2 ≤ α*m := by
    rw [← heq]
    exact centered_bound X d α hd' hα.le hdet'
  have hL : 0 ≤ L :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (Real.sqrt n * (α-1) * (d : ℝ))^2 = (n : ℝ)*d^2*(α-1)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsub : m < (d : ℝ)^2 := by
    rw [div_lt_iff₀ hd', one_mul, Real.sqrt_lt' hd'] at he
    exact he
  have ha : α < 2 := by
    by_contra! ha
    have hmul : (1 : ℝ) ≤ n*(α-1)^2 := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hn) (one_le_pow₀ (by linarith))
    have hle := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ α*(d : ℝ)^2)
    linarith only [hL, hmain, hle, mul_lt_mul_of_pos_left hsub hα']
  have hLpos : 0 < L := by
    let i : Fin n := ⟨0, hn⟩
    have hne : X i i - α*(d : ℝ)*I i i ≠ 0 := by
      rw [sub_ne_zero, show I i i = 1 by simp [I], mul_one]
      exact no_integer_center hn d (C i i) hd α hα ha r hpow
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hne⟩
  rw [lt_div_iff₀ hd']
  apply Real.lt_sqrt_of_sq_lt
  rw [hsq]
  apply lt_of_mul_lt_mul_left _ hα'.le
  change _ < α*m
  linarith only [hmain, hLpos]

/-- A small decoded error forces a determinant of magnitude at least `2^r d^n`. -/
theorem small_det_lower {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hz : Z.rank < n)
    (he : error ((2 : ℤ)^(b*(n-1)+r)) Z K < 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (2 : ℤ)^r * ((2 : ℤ)^b)^n ≤ |((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det| ∧
      Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (↑((2 : ℤ)^b) : ℝ) =
        error ((2 : ℤ)^(b*(n-1)+r)) Z K := by
  let d := (2 : ℤ)^b
  let M := (2 : ℤ)^(b*(n-1)+r)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨A, hr, herr⟩ := model_rank d M hd Z K hg
  refine ⟨A, ?_, herr⟩
  have hsmall : (∑ i, ∑ j, (A i j)^2) < d^2 := by
    have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
    have hm := herr.trans_lt he
    rw [div_lt_iff₀ hd', one_mul, Real.sqrt_lt' hd'] at hm
    exact_mod_cast hm
  let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A
  have hdvd : d*M ∣ C.det := by
    simpa only [pow_one] using dvd_pow_rank C K (d*M) 1 (by rw [hr]; exact hz)
  have hfactor : (2 : ℤ)^r * ((2 : ℤ)^b)^n = d*M := by
    dsimp [d, M]
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have hx : b*(n-1) + b = b*n := by
      rw [← Nat.mul_succ, show (n-1).succ = n by omega]
    omega
  rw [hfactor]
  exact Int.le_of_dvd (abs_pos.mpr (det_ne_of_small d A hsmall)) ((dvd_abs _ _).mpr hdvd)

end ATG
