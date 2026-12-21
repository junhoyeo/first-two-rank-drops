module

public import ATG.SchurBound.Complex

@[expose] public section

/-!
# Spectral energy on real invariant subspaces

The roots are complex, with algebraic multiplicity. The proof extends
an orthonormal basis on the invariant subspace, keeping its entire
singular energy and applying Schur only to the complementary block.
-/

namespace ATG.Second

open Matrix Module Polynomial Finset
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

noncomputable def schurCost (f : ℝ[X]) : ℝ :=
  ((f.map (algebraMap ℝ ℂ)).roots.map (fun z : ℂ => ‖z‖^2)).sum

theorem schurCost_mul {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic) :
    schurCost (p*q) = schurCost p + schurCost q := by
  unfold schurCost
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero (hp.map _).ne_zero (hq.map _).ne_zero),
    Multiset.map_add, Multiset.sum_add]

/-- Squared singular values sum to the squared entrywise energy in
arbitrary orthonormal bases, including for rectangular operators. -/
theorem sv_energy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : E →ₗ[ℝ] F) (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F)
    {n : ℕ} (hn : finrank ℝ E = n) :
    (∑ i : Fin n, (R.singularValues i)^2) =
      ∑ i, ∑ j, (LinearMap.toMatrix a.toBasis b.toBasis R i j)^2 := by
  classical
  let h := R.isSymmetric_adjoint_comp_self
  let c := h.eigenvectorBasis hn
  have he : (∑ i : Fin n, (R.singularValues i)^2) =
      LinearMap.trace ℝ E (R.adjoint ∘ₗ R) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ c.toBasis, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [R.sq_singularValues_fin hn, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis]
    simp only [c, h.apply_eigenvectorBasis hn, map_smul, Finsupp.smul_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self]
    simp
  rw [he, LinearMap.trace_eq_matrix_trace ℝ a.toBasis,
    LinearMap.toMatrix_comp a.toBasis b.toBasis a.toBasis,
    LinearMap.toMatrix_adjoint a b, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply, pow_two]

theorem schur_operator (R : E →ₗ[ℝ] E) :
    schurCost R.charpoly ≤ ∑ i : Fin (finrank ℝ E), (R.singularValues i)^2 := by
  let a := stdOrthonormalBasis ℝ E
  rw [sv_energy R a a rfl, ← LinearMap.charpoly_toMatrix R a.toBasis]
  exact schur_bound_real _

private theorem extend_basis (P : Submodule ℝ E)
    (a : OrthonormalBasis (Fin (finrank ℝ P)) ℝ P) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ P) ⊕ Fin (finrank ℝ E - finrank ℝ P)) ℝ E,
      ∀ i, b (Sum.inl i) = (a i : E) := by
  let I := Fin (finrank ℝ P) ⊕ Fin (finrank ℝ E - finrank ℝ P)
  let s : Set I := Set.range Sum.inl
  let v : I → E := Sum.elim (fun i => (a i : E)) (fun _ => 0)
  have hcard : finrank ℝ E = Fintype.card I := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    have := P.finrank_le
    omega
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨i,rfl⟩⟩ ⟨_, ⟨j,rfl⟩⟩
    change ⟪a i, a j⟫ = _
    rw [a.inner_eq_ite]
    congr 1
    exact propext ⟨fun h => Subtype.ext (congrArg Sum.inl h), fun h =>
      Sum.inl.inj (congrArg Subtype.val h)⟩
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, fun i => hb (Sum.inl i) ⟨i,rfl⟩⟩

/-- Schur estimate for the exterior factor after keeping the whole energy
of a restriction to an invariant subspace. -/
theorem schur_exterior {h : ℕ} (R : E →ₗ[ℝ] E) (P : Submodule ℝ E)
    (T : P →ₗ[ℝ] P) (hn : finrank ℝ P = h) (hT : ∀ x : P, (T x : E) = R x) :
    schurCost R.charpoly - schurCost T.charpoly +
      (∑ i : Fin h, (T.singularValues i)^2) ≤
      ∑ i : Fin (finrank ℝ E), (R.singularValues i)^2 := by
  let a := stdOrthonormalBasis ℝ P
  obtain ⟨b,hb⟩ := extend_basis P a
  let M := LinearMap.toMatrix b.toBasis b.toBasis R
  have h11 : M.toBlocks₁₁ = LinearMap.toMatrix a.toBasis a.toBasis T := by
    ext i j
    change M (Sum.inl i) (Sum.inl j) = _
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply, hb, ← hT]
    rfl
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (Sum.inr i) (Sum.inl j) = 0
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply, hb, ← hT]
    have hx (x : P) : ⟪b (Sum.inr i), (x : E)⟫ = 0 := by
      have hx' := congrArg P.subtype (a.sum_repr x)
      simp only [map_sum, map_smul] at hx'
      change (∑ l, (a.repr x).ofLp l • (a l : E)) = (x : E) at hx'
      rw [← hx', inner_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [inner_smul_right, ← hb, b.inner_eq_ite]
      simp
    exact hx _
  have hcp : R.charpoly = T.charpoly * M.toBlocks₂₂.charpoly := by
    rw [← R.charpoly_toMatrix b.toBasis]
    exact (block_charpoly M h21).trans (by rw [h11, T.charpoly_toMatrix])
  have hsmall := schur_bound_real M.toBlocks₂₂
  have henergy := diagonal_blocks_energy M
  simp only [Real.norm_eq_abs, sq_abs, h11] at henergy
  rw [hcp, schurCost_mul T.charpoly_monic M.toBlocks₂₂.charpoly_monic, add_sub_cancel_left,
    sv_energy T a a hn, sv_energy R b b rfl, add_comm]
  exact (add_le_add le_rfl hsmall).trans henergy

end ATG.Second

