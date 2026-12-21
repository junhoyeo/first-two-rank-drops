module

public import ATG.SecondBlock.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

/-! Splitting the characteristic polynomial along the right eigenline. -/

noncomputable section
namespace ATG.Second.Block

open Module Polynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinates along the unit vector and in its orthogonal complement. -/
def coordinates {e : E} (he : ‖e‖ = 1) : E ≃ₗ[ℝ] ℝ × H e where
  toFun x := (⟪e,x⟫, projection e x)
  invFun x := x.1 • e + (x.2 : E)
  left_inv x := by
    simp only [projection_eq he]
    exact add_sub_cancel _ _
  right_inv x := by
    refine Prod.ext ?_ ?_
    · simp [inner_add_right, inner_smul_right, he, inner_coe]
    · simp
  map_add' x y := by simp [inner_add_right]
  map_smul' a x := by simp [inner_smul_right]

variable [FiniteDimensional ℝ E]

theorem charpoly (A : E →ₗ[ℝ] E) {e : E} {d : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e) :
    A.charpoly = (X + C d) * (R A e).charpoly := by
  let b := Module.finBasis ℝ (H e)
  let a := Basis.singleton Unit ℝ
  let f := (coordinates he).conj A
  let M := LinearMap.toMatrix (a.prod b) (a.prod b) f
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => -d
  let U := M.submatrix Sum.inl Sum.inr
  let T := LinearMap.toMatrix b b (R A e)
  have ha' : f (1,0) = (-d,0) := by
    change (⟪e,A ((1:ℝ) • e + ((0:H e):E))⟫, projection e (A ((1:ℝ) • e + ((0:H e):E)))) = _
    simp [ha, inner_smul_right, he]
  have hb' (x : H e) : (f (0,x)).2 = R A e x := by
    change projection e (A ((0:ℝ) • e + (x:E))) = _
    rw [zero_smul, zero_add]
    rfl
  have hleft (i : Unit) : a.prod b (Sum.inl i) = (1,0) := by
    rw [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    simp [a]
  have hright (i) : a.prod b (Sum.inr i) = (0,b i) := by
    rw [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
  have heq : M = Matrix.fromBlocks D U 0 T := by
    ext (i|i) (j|j)
    · simp only [M, Matrix.fromBlocks_apply₁₁, D, Matrix.of_apply,
        LinearMap.toMatrix_apply, hleft, ha', Basis.prod_repr_inl]
      exact Basis.singleton_repr Unit ℝ _ _
    · rfl
    · simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        hleft, ha', Basis.prod_repr_inr, map_zero, Finsupp.zero_apply]
    · simp only [M, T, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
        hright, Basis.prod_repr_inr, hb']
  have hd : D.charpoly = X + C d := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
    simp [D]
  rw [← (coordinates he).charpoly_conj A, ← LinearMap.charpoly_toMatrix _ (a.prod b)]
  change M.charpoly = _
  rw [heq, Matrix.charpoly_fromBlocks_zero₂₁, hd, LinearMap.charpoly_toMatrix]

end ATG.Second.Block
