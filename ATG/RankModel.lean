module

public import ATG.Model

@[expose] public section

/-!
# Rank-preserving reduction to integral errors

Clearing the grid denominator preserves the full rank value over the reals,
so the same reduction applies to any prescribed loss of rank.
-/

namespace ATG

/-- Encode a fixed grid matrix and wrap matrix by their integral residual,
preserving both the raw rank and the decoded error. -/
theorem model_rank {n : ℕ} (d M : ℤ) (hd : 0 < d)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ) (hg : Grid d Z) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).map
        (fun z => (z : ℝ))).rank = Z.rank ∧
      Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (d : ℝ) = error M Z K := by
  let C := Matrix.of (fun i j => Classical.choose (hg i j))
  let A := C - (d*M) • K - d • (1 : Matrix (Fin n) (Fin n) ℤ)
  have h : ∀ i j, (d : ℝ) * Z i j =
      ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ) := by
    simp only [A, add_sub_cancel, sub_add_cancel]
    exact fun i j => Classical.choose_spec (hg i j)
  refine ⟨A, ?_, (scaled_error hd Z A K h).symm⟩
  have hmat : (d : ℝ) • Z =
      (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).map (fun z => (z : ℝ)) :=
    Matrix.ext h
  rw [← hmat]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors Z
    (mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hd.ne'))

end ATG
