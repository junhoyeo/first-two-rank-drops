module

public import ATG.SecondSpectral.Compression
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# A product bound from the characteristic polynomial

For a singular operator with characteristic polynomial `X * p`,
`p(T)` is the adjugate of `-T`. This identity is valid without an
invertibility or a simple-root assumption, and hence also on nilpotent
cyclic blocks.  We use it to bound the action of `p(T)` on a unit vector.
-/

namespace ATG.Second

open Module LinearMap Polynomial Finset Matrix
open scoped RealInnerProductSpace

private theorem eval_quotient {R : Type*} [Ring R] (x : R) (P A : R[X])
    (h : P * X = A * (X - C x)) : P.eval x = A.coeff 0 := by
  have h0 := congrArg (fun Q : R[X] => Q.coeff 0) h
  simp only [coeff_mul_X_zero, mul_sub, coeff_sub, coeff_mul_C, zero_sub,
    zero_eq_neg] at h0
  have he : P = A.divX * (X - C x) + C (A.coeff 0) := by
    have hd : P * X = (A.divX * (X - C x) + C (A.coeff 0)) * X := by
      rw [h]
      conv_lhs => lhs; rw [← divX_mul_X_add A]
      rw [add_mul, add_mul, mul_assoc, ← X_mul, ← mul_assoc,
        mul_sub (C (A.coeff 0)), ← C_mul, h0, C_0, sub_zero,
        ← mul_assoc X, X_mul]
    ext k
    simpa only [coeff_mul_X] using congrArg (fun Q : R[X] => Q.coeff (k+1)) hd
  rw [he, eval_add, eval_mul_X_sub_C, eval_C, zero_add]

/-- The adjugate form of Cayley–Hamilton at a zero eigenvalue. -/
theorem aeval_charpoly_quotient {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (p : R[X]) (hp : M.charpoly = X * p) :
    aeval M p = (-M).adjugate := by
  have h : M.charpoly • (1 : Matrix ι ι R[X]) = M.charmatrix.adjugate * M.charmatrix :=
    (Matrix.adjugate_mul _).symm
  apply_fun matPolyEquiv at h
  rw [matPolyEquiv_smul_one, hp, mul_comm X, Polynomial.map_mul, Polynomial.map_X,
    map_mul, matPolyEquiv_charmatrix] at h
  have he := eval_quotient M _ _ h
  rw [eval_map] at he
  have h0 : (matPolyEquiv M.charmatrix.adjugate).coeff 0 = (-M).adjugate := by
    rw [coeff_zero_eq_eval_zero, ← (Matrix.scalar ι).map_zero, matPolyEquiv_eval_eq_map,
      ← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  exact he.trans h0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem adjoint_gram_spectrum {n : ℕ} (T : E →ₗ[ℝ] E) (hn : finrank ℝ E = n) :
    T.adjoint.isSymmetric_adjoint_comp_self.eigenvalues hn =
      T.isSymmetric_adjoint_comp_self.eigenvalues hn := by
  rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, LinearMap.adjoint_adjoint]
  let b := Module.finBasis ℝ E
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix (T.adjoint ∘ₗ T) b,
    LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
    Matrix.charpoly_mul_comm]

private theorem adjugate_gram_diagonal {n : ℕ} (T : E →ₗ[ℝ] E)
    (hn : finrank ℝ E = n) (p : ℝ[X]) (hp : T.charpoly = X * p) :
    let b := T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
    let U := aeval T p
    LinearMap.toMatrix b.toBasis b.toBasis (U.adjoint ∘ₗ U) =
      Matrix.diagonal (fun i : Fin n => ∏ j ∈ univ.erase i, (T.singularValues j)^2) := by
  intro b U
  let M := LinearMap.toMatrix b.toBasis b.toBasis T
  have hu : LinearMap.toMatrix b.toBasis b.toBasis U = (-M).adjugate := by
    have hm : M.charpoly = X * p := (T.charpoly_toMatrix b.toBasis).trans hp
    rw [← aeval_charpoly_quotient M p hm]
    exact (aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b.toBasis) T p).symm
  have hd : M * Mᴴ = Matrix.diagonal (fun j : Fin n => (T.singularValues j)^2) := by
    have h := T.adjoint.isSymmetric_adjoint_comp_self.toMatrix_eigenvectorBasis hn
    change LinearMap.toMatrix b.toBasis b.toBasis (T.adjoint.adjoint ∘ₗ T.adjoint) = _ at h
    rw [adjoint_gram_spectrum T hn, LinearMap.adjoint_adjoint,
      LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
      LinearMap.toMatrix_adjoint b b] at h
    simp only [T.sq_singularValues_fin hn]
    exact h
  rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_adjoint b b,
    hu, adjugate_conjTranspose, ← adjugate_mul_distrib, conjTranspose_neg, neg_mul_neg, hd,
    adjugate_diagonal]

private theorem diagonal_gram_bound {n : ℕ} (U : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin n) ℝ E)
    (q : Fin n → ℝ) (hq : LinearMap.toMatrix b.toBasis b.toBasis (U.adjoint ∘ₗ U) =
      Matrix.diagonal q) (x : E) (hx : ‖x‖ = 1) {c : ℝ} (hc : ∀ i, q i ≤ c) :
    ‖U x‖^2 ≤ c := by
  have he (i : Fin n) : ⟪b i, U.adjoint (U x)⟫ = q i * ⟪b i, x⟫ := by
    have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (U.adjoint ∘ₗ U) x
    rw [hq] at h
    simpa only [Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply] using (congrFun h i).symm
  rw [← real_inner_self_eq_norm_sq, ← U.adjoint_inner_right, ← b.sum_inner_mul_inner]
  calc
    _ ≤ ∑ i, c * ⟪b i, x⟫^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [real_inner_comm (b i) x, he]
      exact le_trans (le_of_eq (by ring : ⟪b i, x⟫ * (q i * ⟪b i, x⟫) =
        q i * ⟪b i, x⟫^2)) (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _))
    _ = c := by rw [← mul_sum, b.sum_sq_inner_right, hx]; simp

/-- One can omit one singular direction of a singular block and retain
at least the squared norm of the characteristic quotient on any unit vector.
This includes the one-dimensional case, with the empty product equal to one. -/
theorem cyclic_adjugate_product {h : ℕ} (T : E →ₗ[ℝ] E) (hn : finrank ℝ E = h+1)
    (p : ℝ[X]) (hp : T.charpoly = X * p) (x : E) (hx : ‖x‖ = 1) {c : ℝ}
    (hc : c < ‖aeval T p x‖^2) :
    ∃ s : Finset (Fin (h+1)), s.card = h ∧ c < ∏ j ∈ s, (T.singularValues j)^2 := by
  by_contra! hbad
  apply (not_le.mpr hc)
  refine diagonal_gram_bound _ _ _ (adjugate_gram_diagonal T hn p hp) x hx ?_
  intro i
  apply hbad
  simp

end ATG.Second
