module

public import ATG.Scale
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Row scaling for an arbitrary rank bound

The integral factorization in `restore_lift` becomes an invertible change
of rows over the reals, preserving the entire rank.
-/

namespace ATG

/-- Rescaling unchanged rows preserves a deficit of at least `k` in real rank. -/
theorem scale_rows_rank {n : ℕ} (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ)
    (hs : ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).map
      (fun z => (z : ℝ))).rank + k ≤ n)
    (hd : d ≠ 0) :
    ∃ K' : Matrix (Fin n) (Fin n) ℤ,
      (((scaled d A) + M • K').map (fun z => (z : ℝ))).rank + k ≤ n := by
  obtain ⟨K', D, hn, he⟩ := restore_lift d M A K hd
  have hdet : (D.map (fun z => (z : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hn
  refine ⟨K', ?_⟩
  rw [← he] at hs
  change (((D * (scaled d A + M • K')).map (Int.castRingHom ℝ)).rank + k ≤ n) at hs
  change (D.map (Int.castRingHom ℝ)).det ≠ 0 at hdet
  rw [Matrix.map_mul, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet] at hs
  exact hs

end ATG
