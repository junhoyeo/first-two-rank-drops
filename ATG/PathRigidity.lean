module

public import ATG.Components
public import ATG.Support
public import ATG.Smith.Detect
public import ATG.PathWitness

@[expose] public section

/-!
# Rank loss and signed paths at every nonsingular decoded matrix

The lower bound on grid energy has no size cutoff. Conversely, every
signed path family has decoded determinant one and admits a lift with
the requested loss of rank when the terminal power permits the wrap.
-/

namespace ATG

variable {n : ℕ}

theorem path_rigidity (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hn : ((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0)
    (hr : (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
      ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + k ≤ n) :
    (k:ℤ)*t ≤ (∑ i,∑ j,(A i j)^2) ∧
      ((∑ i,∑ j,(A i j)^2) = (k:ℤ)*t → SignedPaths A k t) := by
  refine assembled_paths b q k t hb ht (fun B => Support.component b q t hb ht B) A hn ?_
  have hs := smithCount_bound (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) K
  rw [Fintype.card_fin, pow_add] at hs
  exact Nat.le_of_add_le_add_left (hr.trans hs)

/-- The determinant of the scaled decoded matrix of a path family.
A nonidentity permutation in the expansion would strictly decrease the
sum of the positions on the paths, although a permutation preserves it. -/
theorem SignedPaths.det {k t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : SignedPaths A k t) (d : ℤ) :
    (d • (1:Matrix (Fin n) (Fin n) ℤ) + A).det = d^n := by
  obtain ⟨f,_,hs⟩ := h
  let pos := Function.extend f (fun p => p.2.val) (fun _ => 0)
  have hlt (i j) (hn : A i j ≠ 0) : pos i < pos j := by
    obtain ⟨r,l,rfl,rfl⟩ := hs i j hn
    simp only [pos, f.injective.extend_apply, Fin.val_castSucc, Fin.val_succ]
    omega
  have hdiag (i) : A i i = 0 := by
    by_contra hn
    exact lt_irrefl _ (hlt i i hn)
  let B := d • (1:Matrix (Fin n) (Fin n) ℤ) + A
  change B.det = _
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply, B,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hdiag, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro σ _ hn
    suffices ∃ j, B (σ j) j = 0 by
      obtain ⟨j,hj⟩ := this
      rw [Finset.prod_eq_zero (f := fun i => B (σ i) i) (Finset.mem_univ j) hj, mul_zero]
    by_contra! hh
    have hstep (i) (hi : σ i ≠ i) : pos (σ i) < pos i := by
      apply hlt
      simpa only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero,
        zero_add] using hh i
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! he
      exact hn (Equiv.ext he)
    have hl (j : Fin n) (_ : j ∈ Finset.univ) : pos (σ j) ≤ pos j := by
      by_cases he : σ j = j
      · rw [he]
      · exact (hstep j he).le
    exact (Finset.sum_lt_sum hl ⟨i, Finset.mem_univ i,hstep i hi⟩).ne (Equiv.sum_comp σ pos)
  · simp

/-- The optimal nonsingular decoded errors are precisely the signed paths.
The inequalities on t express that it is the least terminal exponent
satisfying the divisibility condition. -/
theorem signedPaths_iff (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (hq : q ≤ b*t) (A : Matrix (Fin n) (Fin n) ℤ) :
    SignedPaths A k t ↔
      (∑ i,∑ j,(A i j)^2) = (k:ℤ)*t ∧
      ((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0 ∧
      ∃ K : Matrix (Fin n) (Fin n) ℤ,
        (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
          ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + k ≤ n := by
  constructor
  · intro h
    exact ⟨h.energy,by rw [h.det]; positivity,
      h.lift _ _ (by rw [← pow_mul]; exact pow_dvd_pow _ hq)⟩
  · rintro ⟨he,hn,K,hr⟩
    exact (path_rigidity b q k t hb ht A K hn hr).2 he

/-- The real lower bound and path description, with the full residual of
the given pair (not merely its norm) recovered at equality. -/
theorem path_rigidity_real (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + k ≤ n)
    (hn : (Z - (2:ℝ)^q • K.map (fun z => (z:ℝ))).det ≠ 0) :
    Real.sqrt ((k:ℝ)*t) / (2:ℝ)^b ≤ error ((2:ℤ)^q) Z K ∧
    (error ((2:ℤ)^q) Z K = Real.sqrt ((k:ℝ)*t) / (2:ℝ)^b →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A k t ∧
        ∀ i j, (2:ℝ)^b * Z i j =
          (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ)) := by
  let d := (2:ℤ)^b
  let M := (2:ℤ)^q
  let W := Matrix.of fun i j => Classical.choose (hg i j)
  let A := W - (d*M) • K - d • (1 : Matrix (Fin n) (Fin n) ℤ)
  let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A
  have h (i j) : (d:ℝ) * Z i j = ((C + (d*M) • K) i j : ℝ) := by
    simp only [C, A, add_sub_cancel, sub_add_cancel]
    exact Classical.choose_spec (hg i j)
  have hd : 0 < d := by unfold d; positivity
  have hd' : (d:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  have hc : (d:ℝ) • (Z - (2:ℝ)^q • K.map (fun z => (z:ℝ))) =
      C.map (fun z => (z:ℝ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul,
      mul_sub, h, Matrix.add_apply, Int.cast_add, Int.cast_mul, M, Int.cast_pow, Int.cast_ofNat,
      mul_assoc, add_sub_cancel_right]
  have hdet : C.det ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), Int.cast_det, ← hc, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd') hn
  have hm : (d:ℝ) • Z = (C + (d*M) • K).map (fun z => (z:ℝ)) := Matrix.ext h
  have hr' : ((C + (d*M) • K).map (fun z => (z:ℝ))).rank + k ≤ n := by
    rw [← hm, Matrix.rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero hd')]
    exact hr
  obtain ⟨hle,heq⟩ := path_rigidity b q k t hb ht A K hdet hr'
  have herror := scaled_error hd Z A K h
  simp only [d, M, Int.cast_pow, Int.cast_ofNat] at herror
  rw [herror]
  have hle' : (k:ℝ)*t ≤ ↑(∑ i,∑ j,(A i j)^2) := by exact_mod_cast hle
  refine ⟨div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle') (by positivity), ?_⟩
  intro he
  have hs := (div_left_inj' (by positivity : (2:ℝ)^b ≠ 0)).mp he
  have hs' := congrArg (fun x : ℝ => x^2) hs
  have hnon : (0:ℝ) ≤ ↑(∑ i,∑ j,(A i j)^2) := le_trans (by positivity) hle'
  rw [Real.sq_sqrt hnon, Real.sq_sqrt (by positivity)] at hs'
  refine ⟨A, heq (by exact_mod_cast hs'), fun i j => ?_⟩
  simpa only [C, d, M, Int.cast_pow, Int.cast_ofNat] using h i j

end ATG
