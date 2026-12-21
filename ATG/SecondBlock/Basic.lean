module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-! The orthogonal coordinates for a single removed right eigenline. -/

noncomputable section

namespace ATG.Second.Block

open Module InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev H (e : E) := (ℝ ∙ e)ᗮ

def projection (e : E) : E →ₗ[ℝ] H e := (H e).orthogonalProjectionOnto.toLinearMap

def Y (A : E →ₗ[ℝ] E) (e : E) : H e →ₗ[ℝ] E := A ∘ₗ (H e).subtype

def R (A : E →ₗ[ℝ] E) (e : E) : H e →ₗ[ℝ] H e := projection e ∘ₗ Y A e

def w [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (e : E) : ℝ := ‖(Y A e).adjoint e‖^2

theorem norm_projection_le (e x : E) : ‖projection e x‖ ≤ ‖x‖ :=
  (H e).norm_orthogonalProjectionOnto_apply_le x

theorem norm_R_le (A : E →ₗ[ℝ] E) (e : E) (x : H e) : ‖R A e x‖ ≤ ‖Y A e x‖ :=
  norm_projection_le e (Y A e x)

theorem w_nonneg [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (e : E) : 0 ≤ w A e := sq_nonneg _

@[simp] theorem projection_self (e : E) : projection e e = 0 :=
  Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero e

@[simp] theorem projection_coe (e : E) (x : H e) : projection e x = x :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

theorem inner_coe (e : E) (x : H e) : ⟪e,(x : E)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property

theorem projection_eq {e : E} (he : ‖e‖ = 1) (x : E) :
    (projection e x : E) = x - ⟪e,x⟫ • e := by
  change (ℝ ∙ e)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, Submodule.starProjection_singleton]
  simp [he]

theorem projection_sq {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖x‖^2 = ⟪e,x⟫^2 + ‖projection e x‖^2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ e)
  rw [Submodule.starProjection_singleton] at h
  change ‖x‖^2 = ⟪e,x⟫^2 + ‖(ℝ ∙ e)ᗮ.starProjection x‖^2
  simpa only [he, one_pow, RCLike.ofReal_one, div_one, norm_smul, mul_one, Real.norm_eq_abs,
    sq_abs] using h

theorem Y_projection (A : E →ₗ[ℝ] E) {e : E} {d : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e) :
    Y A e ∘ₗ projection e = A + d • (rankOne ℝ e e).toLinearMap := by
  ext x
  change A (projection e x) = A x + d • (⟪e,x⟫ • e)
  rw [projection_eq he, map_sub, map_smul, ha, neg_smul, smul_neg, sub_neg_eq_add,
    smul_comm]

theorem proj_intertwine (A : E →ₗ[ℝ] E) {e : E} {d : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e) (x : E) :
    projection e (A x) = R A e (projection e x) := by
  change _ = projection e (A (projection e x))
  rw [projection_eq he, map_sub, map_smul, ha, map_sub, map_smul, map_smul, projection_self,
    smul_zero, smul_zero, sub_zero]

end ATG.Second.Block
