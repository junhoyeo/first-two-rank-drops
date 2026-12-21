module

public import ATG.SecondEnergy

@[expose] public section

/-!
# Restriction to rows with positive diagonal

Restricting rows loses at most one rank per omitted coordinate. Expanding
the energies row by row uses only the prescribed eigenvector and its norm.
-/

namespace ATG.Second

open Matrix Finset Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of chosen rows minus their rank is bounded by the nullity
of the original square matrix. -/
theorem row_rank (B : Matrix ι ι ℝ) (s : Finset ι) :
    s.card ≤ (B.submatrix (fun i : s => i.val) id).rank +
      finrank ℝ (LinearMap.ker B.mulVecLin) := by
  let P : Matrix ι s ℝ := Matrix.of fun i j => if j.val = i then 1 else 0
  let L := B.submatrix (fun i : s => i.val) id
  let D := B - P * L
  have hD : D.rank ≤ sᶜ.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have his : i ∈ s := by simpa using hi
    funext j
    change B i j - (P * L) i j = 0
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨i, his⟩ : s)]
    · simp [P,L]
    · intro u hu
      simp [P, show u.val ≠ i from fun h => hu (Subtype.ext h)]
  have hB : B.rank ≤ (P * L).rank + D.rank := by
    have he : P * L + D = B := add_sub_cancel ..
    conv_lhs => rw [← he]
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at hr
  change B.rank + _ = _ at hr
  have hcard := s.card_compl_add_card
  have hle := hB.trans (Nat.add_le_add (Matrix.rank_mul_le_right P L) hD)
  change s.card ≤ L.rank + _
  omega

omit [DecidableEq ι] in
theorem corrected_energy (B : Matrix ι ι ℝ) (x : ι → ℝ) (d : ℝ)
    (hx : ∑ i, (x i)^2 = 1) (he : B *ᵥ x = (-d) • x) (i : ι) :
    (∑ j, ((B + d • vecMulVec x x) i j)^2) =
      (∑ j, (B i j)^2) - d^2 * (x i)^2 := by
  have hi : ∑ j, B i j * x j = -d * x i := congrFun he i
  have h (j) : ((B + d • vecMulVec x x) i j)^2 =
      (B i j)^2 + 2*d*x i * (B i j*x j) + (d^2 * (x i)^2) * (x j)^2 := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hi, hx]
  ring

theorem shifted_row_energy (A : Matrix ι ι ℤ) (i : ι) :
    (∑ j, (((A - 1) i j : ℤ) : ℝ)^2) =
      (∑ j, (A i j : ℝ)^2) + (1 - 2 * (A i i : ℝ)) := by
  have h (j) : (((A - 1) i j : ℤ) : ℝ)^2 =
      (A i j : ℝ)^2 + if i = j then 1 - 2*(A i i : ℝ) else 0 := by
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij]
  simp only [h, Finset.sum_add_distrib]
  simp

theorem shifted_image (A : Matrix ι ι ℤ) (x : ι → ℝ) (d : ℝ)
    (he : A.map (fun z => (z : ℝ)) *ᵥ x = (-d) • x) (s : Finset ι) :
    let E := (A - 1).submatrix (fun i : s => i.val) id
    (∑ i, ((E.map (fun z => (z : ℝ)) *ᵥ x) i)^2) =
      (d+1)^2 * ∑ i : s, (x i.val)^2 := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : ∑ j, (A i.val j : ℝ) * x j = -d * x i.val := congrFun he i.val
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Matrix.submatrix_apply,
    Matrix.sub_apply, id_eq, Int.cast_sub, Matrix.one_apply, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, hu]
  simp
  ring

end ATG.Second
