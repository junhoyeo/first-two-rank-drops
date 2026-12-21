module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The real matrix problem and its equivalent integral formulation. The grid
denominator and the wrap spacing are separate parameters. The sign of the
integer wrap matrix is chosen so that the raw matrix is the decoded matrix
plus a multiple of the spacing.
-/

namespace ATG

/-- All entries belong to the grid with denominator `d`. -/
def Grid {n : ℕ} (d : ℤ) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ a : ℤ, (d : ℝ) * Z i j = a

/-- Absolute Frobenius distance from the identity after subtracting `M • K`. -/
noncomputable def error {n : ℕ} (M : ℤ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  Real.sqrt (∑ i, ∑ j,
    (Z i j - (M : ℝ) * (K i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2)

private theorem rank_lt_iff_det_zero {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    Z.rank < n ↔ Z.det = 0 := by
  constructor
  · intro h
    by_contra hdet
    simp [Matrix.rank_of_det_ne_zero hdet] at h
  · intro hdet
    obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker : LinearMap.ker Z.mulVecLin ≠ ⊥ := by
      intro he
      have hm : v ∈ LinearMap.ker Z.mulVecLin := LinearMap.mem_ker.mpr hk
      rw [he] at hm
      exact hv (by simpa using hm)
    have hpos := Submodule.one_le_finrank_iff.mpr hker
    have hr := Z.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    unfold Matrix.rank
    omega

private theorem scaled_rank {n : ℕ} {d : ℤ} (hd : 0 < d)
    (Z : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (d : ℝ) * Z i j = C i j) :
    Z.rank < n ↔ C.det = 0 := by
  have hmat : (d : ℝ) • Z = C.map (fun a => (a : ℝ)) := Matrix.ext h
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  rw [rank_lt_iff_det_zero, ← Int.cast_eq_zero (α := ℝ) (n := C.det),
    Int.cast_det, ← hmat, Matrix.det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ hd')]

/-- Clearing the denominator rescales the decoded Frobenius error by `d`. -/
theorem scaled_error {n : ℕ} {d M : ℤ} (hd : 0 < d)
    (Z : Matrix (Fin n) (Fin n) ℝ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (d : ℝ) * Z i j =
      ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ)) :
    error M Z K = Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hentry (i j : Fin n) :
      Z i j - (M : ℝ) * (K i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        (A i j : ℝ) / d := by
    have hi := h i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Matrix.one_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero] at hi
    rw [eq_div_iff hd'.ne', mul_comm, mul_sub, mul_sub, hi, Matrix.one_apply]
    ring
  unfold error
  simp only [hentry, div_pow, Int.cast_sum, Int.cast_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd'.le]

/-- Grid-constrained singular matrices and integral singular lifts give exactly
the same attainable error values, including in dimension zero. -/
theorem model_iff {n : ℕ} (d M : ℤ) (hd : 0 < d) (e : ℝ) :
    (∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid d Z ∧ Z.rank < n ∧ error M Z K = e) ↔
    (∃ A K : Matrix (Fin n) (Fin n) ℤ,
      (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).det = 0 ∧
      Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (d : ℝ) = e) := by
  constructor
  · rintro ⟨Z, K, hg, hr, he⟩
    let C := Matrix.of (fun i j => Classical.choose (hg i j))
    let A := C - (d*M) • K - d • (1 : Matrix (Fin n) (Fin n) ℤ)
    have hc : d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K = C := by
      simp only [A, add_sub_cancel, sub_add_cancel]
    have h : ∀ i j, (d : ℝ) * Z i j =
        ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ) := by
      rw [hc]
      exact fun i j => Classical.choose_spec (hg i j)
    exact ⟨A, K, (scaled_rank hd Z _ h).mp hr, (scaled_error hd Z A K h).symm.trans he⟩
  · rintro ⟨A, K, hs, he⟩
    let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K
    let Z := Matrix.of (fun i j => (C i j : ℝ) / (d : ℝ))
    have h : ∀ i j, (d : ℝ) * Z i j = C i j := by
      intro i j
      exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hd.ne')
    exact ⟨Z, K, fun i j => ⟨C i j, h i j⟩, (scaled_rank hd Z C h).mpr hs,
      (scaled_error hd Z A K h).trans he⟩

end ATG
