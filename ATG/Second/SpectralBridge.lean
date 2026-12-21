module

public import ATG.Second.MatrixData
public import ATG.SecondSpectral
public import ATG.SecondBlock
public import ATG.SecondBlock.Contractive
public import ATG.SchurBound
public import ATG.SecondEnergy.Trace

@[expose] public section

/-!
# Combining the singular-value budget with integral characteristic factors
-/

namespace ATG.Second
open Module Polynomial Matrix Finset
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A defect-free map contracts the Euclidean norm. -/
theorem norm_le_of_defect_zero (T : E →ₗ[ℝ] F)
    (hz : (∑ i : Fin (finrank ℝ E), defect ((T.singularValues i)^2)) ≤ 0) (x : E) :
    ‖T x‖ ≤ ‖x‖ := by
  let a := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← T.adjoint_inner_right, ← a.sum_inner_mul_inner,
    ← a.sum_sq_inner_right]
  refine sum_le_sum fun i _ => ?_
  have h := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← T.sq_singularValues_fin rfl i, LinearMap.comp_apply] at h
  rw [real_inner_comm (a i) x, show ⟪a i, T.adjoint (T x)⟫ =
    (T.singularValues i)^2 * ⟪a i, x⟫ from h]
  have hb := contraction_of_zero_defect _ hz i
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ⟪a i, x⟫)]

theorem schur_map (p : ℤ[X]) :
    schurCost (p.map (Int.castRingHom ℝ)) = rootCost p := by
  unfold schurCost rootCost
  rw [roots_sum _ (fun z => ‖z‖^2), Polynomial.map_map]
  have he : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
    ext; simp
  rw [he]

theorem schur_subtract {g D : ℤ[X]} (hg : g.Monic) (hD : D.Monic)
    {R : E →ₗ[ℝ] E} (hc : R.charpoly = (g*D).map (Int.castRingHom ℝ))
    (P : Submodule ℝ E) (T : P →ₗ[ℝ] P) {n : ℕ} (hn : finrank ℝ P = n)
    (hT : ∀ x : P, (T x : E) = R x)
    (hchar : T.charpoly = g.map (Int.castRingHom ℝ)) :
    rootCost D + (∑ i : Fin n, (T.singularValues i)^2) ≤
      ∑ i : Fin (finrank ℝ E), (R.singularValues i)^2 := by
  have h := schur_exterior R P T hn hT
  rw [hc,hchar,schur_map,schur_map,cost_mul _ _ hg hD,add_sub_cancel_left] at h
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem MatrixCyclicData.char_restrict {A : Matrix ι ι ℤ} {b : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D)
    (u : ι → ℤ) (hu : u ≠ 0)
    (hr : ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0) :
    (Block.R (Block.operator A) (Block.unit u)).charpoly =
      (g * D).map (Int.castRingHom ℝ) := by
  have h := Block.charpoly _ (Block.norm_unit hu) (Block.unit_eigen _ A _ hr)
  rw [Block.operator_charpoly,data.characteristic,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,map_neg,map_neg,sub_neg_eq_add] at h
  exact (mul_left_cancel₀ (monic_X_add_C _).ne_zero h).symm

omit [DecidableEq ι] in
theorem unit_coordinates (u : ι → ℤ) (hu : u ≠ 0) :
    (∑ i, ((Block.unit u) i)^2) = 1 := by
  have h := EuclideanSpace.norm_sq_eq (Block.unit u)
  rw [Block.norm_unit hu] at h
  simpa [Real.norm_eq_abs,sq_abs] using h.symm

theorem coordinates_eigen (A : Matrix ι ι ℤ) {b : ℕ} (u : ι → ℤ)
    (hr : ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0) :
    A.map (fun z => (z : ℝ)) *ᵥ (Block.unit u).ofLp =
    (-((2 : ℝ)^b)) • (Block.unit u).ofLp := by
  have h := Block.unit_eigen _ A _ hr
  push_cast at h
  exact congrArg WithLp.ofLp h

/-- Derivation of the main-case arithmetic certificate from the actual
block spectrum, residual energy and a unit-root estimate. -/
theorem MatrixCyclicData.main_of_spectrum {A : Matrix ι ι ℤ} {b S : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D)
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = (S : ℝ) + ((2 : ℝ)^b)^2)
    (u : ι → ℤ) (hu : u ≠ 0)
    (hr : ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hD : rootCost D ≤ (S : ℝ)+1-g.natDegree)
    (hdef : (∑ i : Fin (finrank ℝ (Block.H (Block.unit u))),
      defect (((Block.Y (Block.operator A) (Block.unit u)).singularValues i)^2)) ≤
      (S : ℝ)+1-g.natDegree)
    (hunit : S+1 = g.natDegree → ∀ i, ‖rootsAt g i‖ ≤ 1) :
    MainData b S g := by
  have hd : (g.natDegree : ℝ) ≤ (S : ℝ)+1 := by linarith [cost_nonneg D]
  apply data.main hS (by exact_mod_cast hd) hD hunit
  intro δ χ T hb _ hδ hχ ht hker
  have hd4 : (4 : ℝ) ≤ 2^b :=
    (show (4 : ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact block_trace_estimate A (Block.unit u).ofLp (unit_coordinates u hu)
    (coordinates_eigen _ _ hr) hd4 hχ ht hker (hdef.trans_eq hδ.symm)



/-- If the defect vanishes, every root of the cyclic polynomial is
in the closed unit disk. -/
theorem MatrixCyclicData.contraction {A : Matrix ι ι ℤ} {b : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D)
    (u : ι → ℤ) (hu : u ≠ 0)
    (hr : ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hdef : (∑ i : Fin (finrank ℝ (Block.H (Block.unit u))),
      defect (((Block.Y (Block.operator A) (Block.unit u)).singularValues i)^2)) ≤ 0) :
    ∀ i, ‖rootsAt g i‖ ≤ 1 := by
  intro i
  apply Block.root_norm_le_one (Block.R (Block.operator A) (Block.unit u))
    (fun x => (Block.norm_R_le _ _ _).trans (norm_le_of_defect_zero _ hdef x))
  rw [data.char_restrict u hu hr,Polynomial.map_map,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ by ext; simp,
    Polynomial.map_mul]
  have hmem : rootsAt g i ∈ (g.map (Int.castRingHom ℂ)).roots := by
    have hh : rootsAt g i ∈ factors g := List.getElem_mem _
    simpa [factors] using hh
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (isRoot_of_mem_roots hmem)).trans
    (dvd_mul_right _ _))

end ATG.Second
