module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Singular values under compression

We compare linear maps on possibly different real inner product spaces.
The dimension argument kills the low modes of the smaller operator and
the high modes of the larger one at the same time.  Working directly with
mathlib's zero-padded singular values handles rectangular and zero maps.
-/

namespace ATG.Second

open Module LinearMap Finset
open scoped RealInnerProductSpace

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private noncomputable def svBasis (T : E →ₗ[ℝ] F) :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private theorem sv_expansion (T : E →ₗ[ℝ] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), (T.singularValues i)^2 * ⟪svBasis T i, x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq, ← T.adjoint_inner_right,
    ← (svBasis T).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  have h := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← T.sq_singularValues_fin rfl i, LinearMap.comp_apply] at h
  rw [real_inner_comm (svBasis T i) x, show ⟪svBasis T i, T.adjoint (T x)⟫ =
    (T.singularValues i)^2 * ⟪svBasis T i, x⟫ from h]
  ring

private theorem sv_upper (T : E →ₗ[ℝ] F) (x : E) (k : ℕ)
    (h : ∀ i : Fin (finrank ℝ E), i.val < k → ⟪svBasis T i, x⟫ = 0) :
    ‖T x‖ ^ 2 ≤ (T.singularValues k)^2 * ‖x‖^2 := by
  rw [sv_expansion T x, ← (svBasis T).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases lt_or_ge i.val k with hi | hi
  · rw [h i hi]
    simp
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hi) _)
    (sq_nonneg _)

private theorem sv_lower (T : E →ₗ[ℝ] F) (x : E) (k : ℕ)
    (h : ∀ i : Fin (finrank ℝ E), k < i.val → ⟪svBasis T i, x⟫ = 0) :
    (T.singularValues k)^2 * ‖x‖^2 ≤ ‖T x‖ ^ 2 := by
  rw [sv_expansion T x, ← (svBasis T).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases lt_or_ge k i.val with hi | hi
  · rw [h i hi]
    simp
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hi) _)
    (sq_nonneg _)

/-- The zeroth singular value bounds the norm in every direction. -/
theorem norm_le_of_singular_zero (T : E →ₗ[ℝ] F) (h : (T.singularValues 0)^2 ≤ 1)
    (x : E) : ‖T x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (sv_upper T x 0 (fun _ hi => (Nat.not_lt_zero _ hi).elim)).trans
    (mul_le_of_le_one_left (sq_nonneg _) h)

private theorem sv_common_vector (T : E →ₗ[ℝ] F) (U : G →ₗ[ℝ] H) (J : E →ₗ[ℝ] G)
    {k : ℕ} (hk : k < finrank ℝ E) :
    ∃ x : E, x ≠ 0 ∧
      (∀ i : Fin (finrank ℝ E), k < i.val → ⟪svBasis T i, x⟫ = 0) ∧
      (∀ i : Fin (finrank ℝ G), i.val < k → ⟪svBasis U i, J x⟫ = 0) := by
  let a : Fin (finrank ℝ E - (k+1)) → Fin (finrank ℝ E) :=
    fun i => ⟨i.val + (k+1), by omega⟩
  let b : Fin (min k (finrank ℝ G)) → Fin (finrank ℝ G) :=
    fun i => ⟨i.val, by omega⟩
  let P : E →ₗ[ℝ] (Fin (finrank ℝ E - (k+1)) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (svBasis T (a i))).toLinearMap
  let Q : E →ₗ[ℝ] (Fin (min k (finrank ℝ G)) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (svBasis U (b i))).toLinearMap ∘ₗ J
  have hn : ¬ Function.Injective (P.prod Q) := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at h
    omega
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hn
  have hz : (P.prod Q) (u - v) = 0 := by rw [map_sub, huv, sub_self]
  obtain ⟨hp, hq⟩ := Prod.mk.inj hz
  refine ⟨u - v, sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro i hi
    let j : Fin (finrank ℝ E - (k+1)) := ⟨i.val - (k+1), by omega⟩
    have hij : a j = i := by ext; simp [a, j]; omega
    rw [← hij]
    exact congrFun hp j
  · intro i hi
    let j : Fin (min k (finrank ℝ G)) := ⟨i.val, by omega⟩
    exact congrFun hq j

/-- Pointwise monotonicity of singular values under restriction of the
domain and contraction of the output.  It suffices to compare the two maps
on individual vectors after one contractive linear change of input. -/
theorem singularValues_compression (T : E →ₗ[ℝ] F) (U : G →ₗ[ℝ] H)
    (J : E →ₗ[ℝ] G) (hJ : ∀ x, ‖J x‖ ≤ ‖x‖) (hTU : ∀ x, ‖T x‖ ≤ ‖U (J x)‖)
    (k : ℕ) : T.singularValues k ≤ U.singularValues k := by
  by_cases hk : finrank ℝ E ≤ k
  · rw [T.singularValues_of_finrank_le hk]
    exact U.singularValues_nonneg _
  obtain ⟨x, hx, hxT, hxU⟩ := sv_common_vector T U J (lt_of_not_ge hk)
  have hs : (T.singularValues k)^2 * ‖x‖^2 ≤ (U.singularValues k)^2 * ‖x‖^2 :=
    calc
      _ ≤ ‖T x‖^2 := sv_lower T x k hxT
      _ ≤ ‖U (J x)‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hTU x) _
      _ ≤ (U.singularValues k)^2 * ‖J x‖^2 := sv_upper U (J x) k hxU
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hJ x) _) (sq_nonneg _)
  exact le_of_sq_le_sq ((mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hs)
    (U.singularValues_nonneg _)

end ATG.Second
