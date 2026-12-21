module

public import ATG.SecondEnergy.Rows
public import ATG.SecondEnergy.Compression

@[expose] public section

/-!
# From the defect estimate to a trace bound

All row data used in the numerical estimate are extracted from the input
integer matrix and the negative eigenvector. The spectral input is only
the defect bound for the operator with that eigenline removed.
-/

namespace ATG.Second

open Matrix Finset Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_positive (A : Matrix ι ι ℤ)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ 1 ≤ A i i) :
    (s.card : ℝ) ≤ ∑ i : s, (A i.val i.val : ℝ) ∧
    (A.trace : ℝ) ≤ ∑ i : s, (A i.val i.val : ℝ) := by
  constructor
  · have h := Finset.sum_le_sum (s := univ) (f := fun _ : s => (1 : ℝ))
      (g := fun i : s => (A i.val i.val : ℝ))
      (fun i _ => (show (1:ℝ) ≤ (A i.val i.val : ℝ) by exact_mod_cast (hs _).mp i.property))
    simpa using h
  · rw [Finset.sum_coe_sort s (fun i => (A i i : ℝ)), Matrix.trace, Int.cast_sum]
    simp only [Matrix.diag_apply]
    rw [← Finset.sum_add_sum_compl s (fun i => (A i i : ℝ))]
    apply add_le_of_nonpos_right
    refine Finset.sum_nonpos fun i hi => ?_
    have h : ¬ 1 ≤ A i i := mt (hs i).mpr (mem_compl.mp hi)
    exact_mod_cast (show A i i ≤ 0 by omega)

private theorem row_nullity (A : Matrix ι ι ℤ) (s : Finset ι) (χ δ : ℝ)
    (hker : (finrank ℝ (LinearMap.ker
      (A.map (fun z => (z : ℝ)) - 1).mulVecLin) : ℝ) ≤ δ + χ) :
    let E := (A - 1).submatrix (fun i : s => i.val) id
    (s.card : ℝ) - χ - δ ≤ ((E.map (fun z => (z : ℝ))).rank : ℝ) := by
  let B := A.map (fun z => (z : ℝ)) - 1
  have he : ((A - 1).submatrix (fun i : s => i.val) id).map (fun z => (z : ℝ)) =
      B.submatrix (fun i : s => i.val) id := by
    ext i j
    simp [B, Matrix.one_apply, apply_ite Int.cast]
  have hh : (s.card : ℝ) ≤ ((B.submatrix (fun i : s => i.val) id).rank : ℝ) +
      (finrank ℝ (LinearMap.ker B.mulVecLin) : ℝ) := by exact_mod_cast row_rank B s
  dsimp only
  rw [he]
  change (finrank ℝ (LinearMap.ker B.mulVecLin) : ℝ) ≤ δ + χ at hker
  linarith

private theorem row_energy_eq (A : Matrix ι ι ℤ) (x : ι → ℝ) (d : ℝ) (s : Finset ι)
    (hx : ∑ i, (x i)^2 = 1) (ha : A.map (fun z => (z : ℝ)) *ᵥ x = (-d) • x) :
    let E := (A - 1).submatrix (fun i : s => i.val) id
    let Y := A.map (fun z => (z : ℝ)) + d • vecMulVec x x
    (∑ i, ∑ j, (E i j : ℝ)^2) = (∑ i : s, ∑ j, (Y i.val j)^2) - s.card +
      d^2 * (∑ i : s, (x i.val)^2) - 2 * ((∑ i : s, (A i.val i.val : ℝ)) - s.card) := by
  dsimp only
  simp only [Matrix.submatrix_apply, id_eq, shifted_row_energy, corrected_energy _ x d hx ha,
    Matrix.map_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  ring

/-- Trace bound for the integer matrix with a full-sized rank-one correction. -/
theorem matrix_trace_estimate (A : Matrix ι ι ℤ) (x : ι → ℝ) {d δ χ T : ℝ}
    (hx : ∑ i, (x i)^2 = 1) (ha : A.map (fun z => (z : ℝ)) *ᵥ x = (-d) • x)
    (hd : 4 ≤ d) (hχ : χ ≤ 1) (ht : T ≤ d + (A.trace : ℝ) + δ - χ)
    (hker : (finrank ℝ (LinearMap.ker
      (A.map (fun z => (z : ℝ)) - 1).mulVecLin) : ℝ) ≤ δ + χ)
    (hY : let Y := A.map (fun z => (z : ℝ)) + d • vecMulVec x x
          (∑ i : Fin (finrank ℝ (EuclideanSpace ℝ ι)),
            defect ((Y.toEuclideanLin.singularValues i)^2)) ≤ δ) :
    T ≤ d + δ + 4/3*(4*δ + Real.log d) + 1/3 := by
  let s := univ.filter (fun i => 1 ≤ A i i)
  let E := (A - 1).submatrix (fun i : s => i.val) id
  let Y := A.map (fun z => (z : ℝ)) + d • vecMulVec x x
  let x₀ := ∑ i : s, (x i.val)^2
  have hx₀ : 0 ≤ x₀ := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hk, hs⟩ := trace_positive A s (fun i => by simp [s])
  obtain ⟨β, hβ, hsum⟩ := row_spectrum Y s hY
  obtain ⟨σ, hσ, hp, hmax, hE⟩ := integral_spectrum E x hx
  have himage : (∑ i, ((E.map (fun z => (z : ℝ)) *ᵥ x) i)^2) = (d+1)^2 * x₀ :=
    shifted_image A x d ha s
  rw [himage] at hmax
  apply trace_estimate hd hχ hk (by linarith only [hs, ht]) hx₀ β hβ σ hσ hp hmax
    (row_nullity A s χ δ hker)
  rw [hE, hsum]
  exact row_energy_eq A x d s hx ha

/-- The equivalent trace bound using the compressed map on the orthogonal
complement, which is the form produced by the cyclic spectral estimate. -/
theorem block_trace_estimate (A : Matrix ι ι ℤ) (x : ι → ℝ) {d δ χ T : ℝ}
    (hx : ∑ i, (x i)^2 = 1) (ha : A.map (fun z => (z : ℝ)) *ᵥ x = (-d) • x)
    (hd : 4 ≤ d) (hχ : χ ≤ 1) (ht : T ≤ d + (A.trace : ℝ) + δ - χ)
    (hker : (finrank ℝ (LinearMap.ker
      (A.map (fun z => (z : ℝ)) - 1).mulVecLin) : ℝ) ≤ δ + χ)
    (hY : let e := WithLp.toLp 2 x
          let B := A.map (fun z => (z : ℝ))
          (∑ i : Fin (finrank ℝ (Block.H e)),
            defect (((Block.Y B.toEuclideanLin e).singularValues i)^2)) ≤ δ) :
    T ≤ d + δ + 4/3*(4*δ + Real.log d) + 1/3 :=
  matrix_trace_estimate A x hx ha hd hχ ht hker (full_matrix_defect _ x d δ hx ha hY)

end ATG.Second
