module

public import ATG.SecondCompat.Basic
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

/-! # Rank and nullity under extension of the scalar field -/

namespace ATG.Second.Compat
open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_map_field {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : Matrix ι ι K) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨V,U,e,hv,hu,he⟩ := A.exists_rank_normal_form
  have unit (X : Matrix ι ι K) (h : IsUnit X) : IsUnit (X.map f).det := by
    change IsUnit (f.mapMatrix X).det
    rw [← f.map_det]
    exact ((isUnit_iff_isUnit_det X).mp h).map f
  have hn : (V * A * U).rank = A.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det U).mp hu),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det V).mp hv)]
  have hn' : ((V * A * U).map f).rank = (A.map f).rank := by
    rw [Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (unit U hu),
      rank_mul_eq_right_of_isUnit_det _ _ (unit V hv)]
  rw [← hn', ← hn]
  suffices ∀ B : Matrix ι ι K, (∃ w, B = diagonal w) → (B.map f).rank = B.rank by
    apply this
    rw [he, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]
    exact ⟨_,rfl⟩
  rintro B ⟨w,rfl⟩
  rw [diagonal_map (map_zero f), rank_diagonal, rank_diagonal]
  simp

theorem rank_rat_real (A : Matrix ι ι ℤ) :
    (A.map (fun z => (z : ℝ))).rank = (A.map (algebraMap ℤ ℚ)).rank := by
  have he : A.map (fun z => (z : ℝ)) =
      (A.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) := by
    ext i j
    simp
  rw [he, rank_map_field]

theorem ker_rat_real (A : Matrix ι ι ℤ) :
    finrank ℝ (LinearMap.ker (A.map (fun z => (z : ℝ))).mulVecLin) =
      finrank ℚ (LinearMap.ker (A.map (algebraMap ℤ ℚ)).mulVecLin) := by
  have hr := rank_rat_real A
  have hx := (A.map (fun z => (z : ℝ))).mulVecLin.finrank_range_add_finrank_ker
  have hy := (A.map (algebraMap ℤ ℚ)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hx hy
  unfold Matrix.rank at hr
  omega

theorem ker_restrict_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Submodule K V} {T : Module.End K V} (hi : P ≤ P.comap T)
    (hle : LinearMap.ker T ≤ P) :
    finrank K (LinearMap.ker (T.restrict hi)) = finrank K (LinearMap.ker T) := by
  rw [LinearMap.ker_restrict]
  exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq

theorem rank_restricted (d : ℤ) (hd : 0 < d) (A : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0)
    (hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin) :
    finrank ℚ (LinearMap.range ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict (p := W v) (q := W v) hP)) + 1 =
      (A.map (fun z => (z : ℝ))).rank := by
  let T := (A.map (algebraMap ℤ ℚ)).mulVecLin
  have hle : LinearMap.ker T ≤ W v := by
    intro x hx
    have hh := left_eigen d A v hl x
    rw [show (A.map (algebraMap ℤ ℚ)).mulVecLin x = 0 from hx, dotProduct_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hd.ne'))
  have hx := (T.restrict (p := W v) (q := W v) hP).finrank_range_add_finrank_ker
  have hy := T.finrank_range_add_finrank_ker
  have hz := codim_one u v hc
  rw [ker_restrict_eq hP hle] at hx
  rw [finrank_pi] at hy
  rw [rank_rat_real]
  change finrank ℚ (LinearMap.range (T.restrict (p := W v) (q := W v) hP)) + 1 = finrank ℚ (LinearMap.range T)
  unfold T at *
  omega

theorem nullity_restricted (d : ℤ) (hd : 0 < d) (A : Matrix ι ι ℤ) (v : ι → ℤ)
    (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0)
    (hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin) :
    finrank ℝ (LinearMap.ker (A.map (fun z => (z:ℝ)) - 1).mulVecLin) =
      finrank ℚ (LinearMap.ker ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict (p := W v) (q := W v) hP - 1)) := by
  let T := (A.map (algebraMap ℤ ℚ)).mulVecLin
  have hle : LinearMap.ker (T-1) ≤ W v := by
    intro x hx
    have he : T x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    have hh := left_eigen d A v hl x
    rw [show (A.map (algebraMap ℤ ℚ)).mulVecLin x = x from he] at hh
    have hd' : (0:ℚ) < d := Int.cast_pos.mpr hd
    change (fun i => (v i : ℚ)) ⬝ᵥ x = 0
    exact (mul_eq_zero.mp (show (1 + (d:ℚ))*((fun i => (v i : ℚ)) ⬝ᵥ x) = 0 from by
      rw [add_mul, one_mul, ← eq_neg_iff_add_eq_zero, ← neg_mul]; exact hh)).resolve_left
        (by positivity)
  have hi : W v ≤ (W v).comap (T-1) := fun x hx => (W v).sub_mem (hP hx) hx
  have hrest : T.restrict (p := W v) (q := W v) hP - 1 = (T-1).restrict (p := W v) (q := W v) hi := rfl
  have he : (A-1).map (fun z => (z:ℝ)) = A.map (fun z => (z:ℝ)) - 1 := by
    ext i j
    simp [Matrix.one_apply]
  have he' : ((A-1).map (algebraMap ℤ ℚ)).mulVecLin = T - 1 := by
    have he'' : (A-1).map (algebraMap ℤ ℚ) = A.map (algebraMap ℤ ℚ) - 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [he'']
    apply LinearMap.ext
    intro x
    rw [mulVecLin_apply, sub_mulVec, one_mulVec]
    rfl
  rw [← he, ker_rat_real, he', hrest, ker_restrict_eq hi hle]

end ATG.Second.Compat
