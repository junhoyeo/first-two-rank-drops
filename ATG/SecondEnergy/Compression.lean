module

public import ATG.SecondBlock.Energy
public import ATG.SecondSpectral

@[expose] public section

/-!
# Spectral control of the positive-diagonal rows

After deleting the eigenline in the domain, putting it back as a zero
direction costs no defect. Restricting the range to a subset of rows cannot
increase any singular value.
-/

namespace ATG.Second

open Matrix Finset Module InnerProductSpace
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rectangular_energy (A : Matrix κ ι ℝ) :
    Block.energy A.toEuclideanLin = ∑ i, ∑ j, (A i j)^2 := by
  let b := EuclideanSpace.basisFun ι ℝ
  let c := EuclideanSpace.basisFun κ ℝ
  rw [Block.energy_trace, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    LinearMap.toMatrix_comp b.toBasis c.toBasis b.toBasis, LinearMap.toMatrix_adjoint b c,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  unfold b c
  rw [LinearMap.toMatrix_toLin, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem row_spectrum (Y : Matrix ι ι ℝ) (s : Finset ι) {δ : ℝ}
    (hY : (∑ i : Fin (finrank ℝ (EuclideanSpace ℝ ι)),
        defect ((Y.toEuclideanLin.singularValues i)^2)) ≤ δ) :
    ∃ β : Fin s.card → ℝ, (∑ i, defect (β i)) ≤ δ ∧
      (∑ i, β i) = ∑ i : s, ∑ j, (Y i.val j)^2 := by
  let L := Y.submatrix (fun i : s => i.val) id
  let T := L.toEuclideanLin
  have hn : s.card ≤ finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    exact card_le_univ _
  have hcomp (x : EuclideanSpace ℝ ι) : ‖T x‖ ≤ ‖Y.toEuclideanLin x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ i : s, ((Y.toEuclideanLin x) i.val)^2) ≤ _
    rw [Finset.sum_coe_sort s (fun i => ((Y.toEuclideanLin x) i)^2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  refine ⟨fun i => (T.singularValues i)^2, ?_, ?_⟩
  · apply restricted_defect hY (Fin.castLEEmb hn)
    intro i
    exact pow_le_pow_left₀ (T.singularValues_nonneg _)
      (singularValues_compression T Y.toEuclideanLin LinearMap.id (fun _ => le_rfl) hcomp i) _
  · refine Eq.trans ?_ (rectangular_energy L)
    change (∑ i : Fin s.card, (T.singularValues i)^2) =
      ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ ι)), (T.singularValues i)^2
    rw [Fin.sum_univ_eq_sum_range (fun i => (T.singularValues i)^2),
      Fin.sum_univ_eq_sum_range (fun i => (T.singularValues i)^2)]
    apply Finset.sum_subset (Finset.range_mono hn)
    intro i _ hi
    have hr : finrank ℝ (LinearMap.range T) ≤ s.card := by
      simpa only [finrank_euclideanSpace, Fintype.card_coe] using (LinearMap.range T).finrank_le
    rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr
      (hr.trans (not_lt.mp (mt Finset.mem_range.mpr hi)))]
    simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem full_defect (A : E →ₗ[ℝ] E) {e : E} {d δ : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e)
    (hY : (∑ i : Fin (finrank ℝ (Block.H e)),
      defect (((Block.Y A e).singularValues i)^2)) ≤ δ) :
    (∑ i : Fin (finrank ℝ E),
      defect (((A + d • (rankOne ℝ e e).toLinearMap).singularValues i)^2)) ≤ δ := by
  rw [← Block.Y_projection A he ha]
  let Y := Block.Y A e
  let T := Y ∘ₗ Block.projection e
  have hle (i : ℕ) : T.singularValues i ≤ Y.singularValues i :=
    singularValues_compression T Y (Block.projection e) (Block.norm_projection_le e)
      (fun _ => le_rfl) i
  refine le_trans (Finset.sum_le_sum (s := univ) (fun i _ =>
    defect_mono (pow_le_pow_left₀ (T.singularValues_nonneg i) (hle i) 2))) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => defect ((Y.singularValues i)^2))]
  change (∑ i : Fin (finrank ℝ (Block.H e)), defect ((Y.singularValues i)^2)) ≤ δ at hY
  rw [Fin.sum_univ_eq_sum_range (fun i => defect ((Y.singularValues i)^2))] at hY
  refine le_trans (le_of_eq (Finset.sum_subset
    (Finset.range_mono (Block.H e).finrank_le) ?_).symm) hY
  intro i _ hi
  rw [Y.singularValues_of_finrank_le (not_lt.mp (mt Finset.mem_range.mpr hi))]
  norm_num [defect]

theorem full_matrix_defect (B : Matrix ι ι ℝ) (x : ι → ℝ) (d δ : ℝ)
    (hx : ∑ i, (x i)^2 = 1) (ha : B *ᵥ x = (-d) • x)
    (hY : let e := WithLp.toLp 2 x
          (∑ i : Fin (finrank ℝ (Block.H e)),
            defect (((Block.Y B.toEuclideanLin e).singularValues i)^2)) ≤ δ) :
    (∑ i : Fin (finrank ℝ (EuclideanSpace ℝ ι)),
      defect (((B + d • vecMulVec x x).toEuclideanLin.singularValues i)^2)) ≤ δ := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have he : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]
    exact hx
  have hb : B.toEuclideanLin e = (-d) • e := by
    apply WithLp.ofLp_injective
    exact ha
  have hv : (vecMulVec x x).toEuclideanLin = (rankOne ℝ e e).toLinearMap := by
    apply LinearMap.ext
    intro y
    apply WithLp.ofLp_injective
    change (vecMulVec x x) *ᵥ y.ofLp = ⟪e,y⟫ • x
    rw [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    ext i
    simp [e, dotProduct, mul_comm]
  rw [map_add, map_smul, hv]
  exact full_defect _ he hb hY

end ATG.Second
