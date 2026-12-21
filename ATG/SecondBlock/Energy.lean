module

public import ATG.SecondBlock.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-! Trace identities for removing the first column and the first row. -/

noncomputable section
namespace ATG.Second.Block

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def energy (T : E →ₗ[ℝ] F) := ∑ i : Fin (finrank ℝ E), (T.singularValues i)^2

theorem energy_trace (T : E →ₗ[ℝ] F) :
    energy T = trace ℝ E (T.adjoint ∘ₗ T) := by
  unfold energy
  simp only [T.sq_singularValues_fin rfl]
  exact (T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues rfl).symm

theorem energy_basis {ι : Type*} [Fintype ι] (T : E →ₗ[ℝ] F)
    (b : OrthonormalBasis ι ℝ E) : energy T = ∑ i, ‖T (b i)‖^2 := by
  rw [energy_trace, trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => by
    rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem energy_Y (A : E →ₗ[ℝ] E) {e : E} {d : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e) :
    energy (Y A e) = energy A - d^2 := by
  have hadj : (H e).subtype.adjoint = projection e := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [adjoint_inner_right]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y x).symm
  have hsub : (H e).subtype ∘ₗ projection e = LinearMap.id - (rankOne ℝ e e).toLinearMap := by
    ext x
    exact projection_eq he x
  have hr : (rankOne ℝ e e).toLinearMap ∘ₗ (A.adjoint ∘ₗ A) =
      (rankOne ℝ e (A.adjoint (A e))).toLinearMap := by
    ext x
    change ⟪e,A.adjoint (A x)⟫ • e = ⟪A.adjoint (A e),x⟫ • e
    rw [adjoint_inner_right, adjoint_inner_left]
  rw [energy_trace, energy_trace, Y, adjoint_comp, hadj, comp_assoc,
    ← comp_assoc (H e).subtype A A.adjoint, ← comp_assoc (H e).subtype,
    trace_comp_comm', ← comp_assoc, hsub, sub_comp, id_comp, hr, map_sub,
    InnerProductSpace.trace_rankOne, adjoint_inner_left, real_inner_self_eq_norm_sq,
    ha, norm_smul, he, mul_one, norm_neg, Real.norm_eq_abs, sq_abs]

theorem energy_R (A : E →ₗ[ℝ] E) {e : E} (he : ‖e‖ = 1) :
    energy (R A e) = energy (Y A e) - w A e := by
  let b := stdOrthonormalBasis ℝ (H e)
  have h (i) : ‖Y A e (b i)‖^2 = ⟪(Y A e).adjoint e,b i⟫^2 + ‖R A e (b i)‖^2 := by
    rw [adjoint_inner_left]
    exact projection_sq he (Y A e (b i))
  rw [energy_basis _ b, energy_basis _ b]
  simp_rw [h]
  rw [Finset.sum_add_distrib, b.sum_sq_inner_left, w, add_sub_cancel_left]

theorem matrix_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    energy A.toEuclideanLin = ∑ i, ∑ j, (A i j)^2 := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [energy_trace, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  unfold b
  rw [LinearMap.toMatrix_toLin, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

end ATG.Second.Block
