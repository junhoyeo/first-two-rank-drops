module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Tactic.Linarith

@[expose] public section

open Module Matrix Polynomial Finset
open scoped ComplexConjugate Matrix

/-!
# Schur's inequality

Choose one unit eigenvector, complete to an orthonormal basis, and
apply induction to the bottom-right block. Each induction step
uses the trace of M M* for the change-of-basis identity.
-/

namespace ATG.Second

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem energy_trace (M : Matrix ι ι ℂ) :
    ((∑ i, ∑ j, ‖M i j‖^2 : ℝ) : ℂ) = (M * Mᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

private theorem energy_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (a : OrthonormalBasis ι ℂ E) (b : OrthonormalBasis κ ℂ E) :
    (∑ i, ∑ j, ‖LinearMap.toMatrix a.toBasis a.toBasis T i j‖^2) =
    ∑ i, ∑ j, ‖LinearMap.toMatrix b.toBasis b.toBasis T i j‖^2 := by
  apply Complex.ofReal_injective
  rw [energy_trace, energy_trace, ← LinearMap.toMatrix_adjoint a a,
    ← LinearMap.toMatrix_adjoint b b, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
    ← LinearMap.trace_eq_matrix_trace, ← LinearMap.trace_eq_matrix_trace]

omit [DecidableEq ι] [DecidableEq κ] in
theorem diagonal_blocks_energy {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) :
    (∑ i, ∑ j, ‖M.toBlocks₁₁ i j‖^2) + (∑ i, ∑ j, ‖M.toBlocks₂₂ i j‖^2)
      ≤ ∑ i, ∑ j, ‖M i j‖^2 := by
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem block_charpoly {𝕜 : Type*} [CommRing 𝕜] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜)
    (h : M.toBlocks₂₁ = 0) :
    M.charpoly = M.toBlocks₁₁.charpoly * M.toBlocks₂₂.charpoly := by
  have he := fromBlocks_toBlocks M
  rw [h] at he
  exact (congrArg Matrix.charpoly he).symm.trans (charpoly_fromBlocks_zero₂₁ _ _ _)

private theorem split_block {n : ℕ} (M : Matrix ι ι ℂ) (hn : Fintype.card ι = n+1) :
    ∃ B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ, B.toBlocks₂₁ = 0 ∧
      B.charpoly = M.charpoly ∧
      (∑ i, ∑ j, ‖B i j‖^2) = ∑ i, ∑ j, ‖M i j‖^2 := by
  let E := EuclideanSpace ℂ ι
  let a := EuclideanSpace.basisFun ι ℂ
  let T : E →ₗ[ℂ] E := (LinearMap.toMatrix a.toBasis a.toBasis).symm M
  have ht : LinearMap.toMatrix a.toBasis a.toBasis T = M :=
    LinearEquiv.apply_symm_apply _ _
  have hc : finrank ℂ E = n+1 := by simp [E,hn]
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℂ) (by omega)
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  let y := ((‖x‖ : ℂ)⁻¹) • x
  have hy : ‖y‖ = 1 := by
    rw [show y = _ from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2)]
  let j : Unit ⊕ Fin n := Sum.inl ()
  have hcard : finrank ℂ E = Fintype.card (Unit ⊕ Fin n) := by simp [hc,add_comm]
  have ho : Orthonormal ℂ (({j} : Set (Unit ⊕ Fin n)).domRestrict (fun _ => y)) :=
    orthonormal_subsingleton_iff.mpr fun _ => hy
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hcard
  have heig : T (b j) = μ • b j := by
    rw [hb j (Set.mem_singleton _)]
    simp only [y, map_smul, hx.apply_eq_smul]
    exact smul_comm _ _ _
  refine ⟨LinearMap.toMatrix b.toBasis b.toBasis T, ?_, ?_, ?_⟩
  · ext i u
    cases u
    change LinearMap.toMatrix b.toBasis b.toBasis T (Sum.inr i) j = 0
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, heig]
    simp [j]
  · exact (T.charpoly_toMatrix _).trans ((T.charpoly_toMatrix a.toBasis).symm.trans
      (congrArg Matrix.charpoly ht))
  · simpa only [ht] using energy_invariant T b a

private theorem one_energy (B : Matrix Unit Unit ℂ) :
    (B.charpoly.roots.map (fun z : ℂ => ‖z‖^2)).sum =
      ∑ i, ∑ j, ‖B i j‖^2 := by
  have hb : B.charpoly = X - C (B () ()) := by
    rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ ()]
    simp [charmatrix]
  simp [hb]

private theorem schur_ind (n : ℕ) :
    ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (M.charpoly.roots.map (fun z : ℂ => ‖z‖^2)).sum ≤
        ∑ i, ∑ j, ‖M i j‖^2 := by
  induction n with
  | zero => intro M; simp [Matrix.charpoly_isEmpty]
  | succ n ih =>
    intro M
    obtain ⟨B,hz,hc,he⟩ := split_block M (Fintype.card_fin (n+1))
    rw [← hc, ← he, block_charpoly B hz, roots_mul
      (mul_ne_zero B.toBlocks₁₁.charpoly_monic.ne_zero B.toBlocks₂₂.charpoly_monic.ne_zero),
      Multiset.map_add, Multiset.sum_add, one_energy]
    exact (add_le_add le_rfl (ih B.toBlocks₂₂)).trans (diagonal_blocks_energy B)

/-- Schur's bound for arbitrary square complex matrices, with the roots
of the characteristic polynomial counted with multiplicity. -/
theorem schur_bound (M : Matrix ι ι ℂ) :
    (M.charpoly.roots.map (fun z : ℂ => ‖z‖^2)).sum ≤ ∑ i, ∑ j, ‖M i j‖^2 := by
  let e := Fintype.equivFin ι
  have h := schur_ind _ (M.reindex e e)
  rw [charpoly_reindex] at h
  exact h.trans_eq (by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp)

/-- Real matrices are complexified only for the characteristic roots. -/
theorem schur_bound_real (M : Matrix ι ι ℝ) :
    (((M.charpoly.map (algebraMap ℝ ℂ)).roots).map (fun z : ℂ => ‖z‖^2)).sum ≤
      ∑ i, ∑ j, (M i j)^2 := by
  rw [← Matrix.charpoly_map]
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    schur_bound (M.map (algebraMap ℝ ℂ))

end ATG.Second

