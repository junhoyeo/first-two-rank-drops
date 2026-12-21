module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Complex roots of a real contraction

A real contraction is also contractive on complex coordinate vectors:
apply the real inequalities to the real and imaginary parts separately.
-/

namespace ATG.Second.Block

open Module Matrix Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
private theorem coordinate_bound (R : E →ₗ[ℝ] E) (h : ∀ x, ‖R x‖ ≤ ‖x‖)
    (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ) :
    (∑ i, ((LinearMap.toMatrix b.toBasis b.toBasis R *ᵥ v) i)^2) ≤ ∑ i, (v i)^2 := by
  obtain ⟨x,rfl⟩ := b.toBasis.equivFun.surjective v
  rw [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  simp only [b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    b.sum_sq_inner_right]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) _

omit [DecidableEq ι] in
private theorem complex_bound (M : Matrix ι ι ℝ)
    (h : ∀ v : ι → ℝ, (∑ i, ((M *ᵥ v) i)^2) ≤ ∑ i, (v i)^2) (v : ι → ℂ) :
    (∑ i, Complex.normSq (((M.map (algebraMap ℝ ℂ)) *ᵥ v) i)) ≤
      ∑ i, Complex.normSq (v i) := by
  let u := fun i => (v i).re
  let w := fun i => (v i).im
  have hr (i) : (((M.map (algebraMap ℝ ℂ)) *ᵥ v) i).re = (M *ᵥ u) i := by
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, u]
  have hi (i) : (((M.map (algebraMap ℝ ℂ)) *ᵥ v) i).im = (M *ᵥ w) i := by
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, w]
  simp only [Complex.normSq_apply, hr, hi, ← sq, sum_add_distrib]
  exact add_le_add (h u) (h w)

/-- Every complex root of the characteristic polynomial of a real
contraction lies in the closed unit disk. -/
theorem root_norm_le_one (R : E →ₗ[ℝ] E) (h : ∀ x, ‖R x‖ ≤ ‖x‖)
    (z : ℂ) (hz : Polynomial.IsRoot (R.charpoly.map (algebraMap ℝ ℂ)) z) : ‖z‖ ≤ 1 := by
  let b := stdOrthonormalBasis ℝ E
  let M := LinearMap.toMatrix b.toBasis b.toBasis R
  let B := M.map (algebraMap ℝ ℂ)
  have he : Module.End.HasEigenvalue B.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    rw [← LinearMap.charpoly_toMatrix R b.toBasis, ← Matrix.charpoly_map] at hz
    exact hz
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hmul : B *ᵥ v = z • v := hv.apply_eq_smul
  have hp : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.2
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  have hc := complex_bound M (coordinate_bound R h b) v
  change (∑ i, Complex.normSq ((B *ᵥ v) i)) ≤ _ at hc
  rw [hmul] at hc
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum] at hc
  have hsq : Complex.normSq z ≤ 1 :=
    (mul_le_mul_iff_left₀ hp).mp (hc.trans_eq (one_mul _).symm)
  rw [Complex.normSq_eq_norm_sq] at hsq
  exact le_of_sq_le_sq (by simpa using hsq) zero_le_one

end ATG.Second.Block
