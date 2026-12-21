module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
An integral lift of real corank at least `k` forces a factor `M ^ k` in
the determinant of every matrix congruent to it modulo `M`.
-/

namespace ATG

open Matrix

private theorem rank_add_le {n : ℕ} (B D : Matrix (Fin n) (Fin n) ℝ) :
    (B + D).rank ≤ B.rank + D.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Replacing fewer than `k` rows of a matrix of corank at least `k`
cannot give it a nonzero determinant. -/
private theorem det_zero_of_replacing_rows {n : ℕ}
    (B X : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n))
    (h : ∀ i ∉ s, ∀ j, X i j = B i j)
    (hr : (B.map (fun z => (z : ℝ))).rank + s.card < n) :
    X.det = 0 := by
  let Y := B.map (fun z => (z : ℝ))
  let Z := X.map (fun z => (z : ℝ))
  have hs : (Z - Y).rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    simp [Y, Z, h i hi, Matrix.row_apply]
  have hlt : Z.rank < n := by
    have hle := rank_add_le Y (Z - Y)
    rw [add_sub_cancel] at hle
    exact lt_of_le_of_lt (hle.trans (Nat.add_le_add_left hs Y.rank)) hr
  by_contra hdet
  have hne : Z.det ≠ 0 := by
    change (X.map (fun z => (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  simp [Matrix.rank_of_det_ne_zero hne] at hlt

/-- In the multilinear expansion of the determinant, each term either
vanishes by the rank bound or contains at least `k` factors of `M`. -/
theorem dvd_pow_rank {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℤ) (M : ℤ) (k : ℕ)
    (hr : ((C + M • K).map (fun z => (z : ℝ))).rank + k ≤ n) :
    M^k ∣ C.det := by
  let B := C + M • K
  let D := -K
  have hC : C = M • D + B := by
    simp [B, D]
  rw [hC]
  change M^k ∣ detRowAlternating ((M • D).row + B.row)
  rw [AlternatingMap.map_add_univ]
  refine Finset.dvd_sum fun s _ => ?_
  let X := Matrix.of (s.piecewise (M • D).row B.row)
  change M^k ∣ X.det
  by_cases hs : s.card < k
  · have hlt : (B.map (fun z => (z : ℝ))).rank + s.card < n :=
      lt_of_lt_of_le (Nat.add_lt_add_left hs _) hr
    have heq : ∀ i ∉ s, ∀ j, X i j = B i j := by
      intro i hi j
      simp [X, Finset.piecewise, hi, Matrix.row_apply]
    rw [det_zero_of_replacing_rows B X s heq hlt]
    exact dvd_zero _
  · let W := Matrix.of (s.piecewise D.row B.row)
    let w := fun i => if i ∈ s then M else 1
    have heq : X = Matrix.of (fun i j => w i * W i j) := by
      ext i j
      by_cases hi : i ∈ s <;>
        simp only [X, W, w, Finset.piecewise, hi, Matrix.row_apply, Matrix.of_apply, ite_true,
          ite_false, Matrix.smul_apply, smul_eq_mul, one_mul]
    have hp : (∏ i, w i) = M^s.card := by
      simp only [w, Fintype.prod_ite_mem s (fun _ => M), Finset.prod_const]
    rw [heq, Matrix.det_mul_column, hp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow M (le_of_not_gt hs)) _

end ATG
