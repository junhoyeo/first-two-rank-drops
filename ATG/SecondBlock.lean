module

public import ATG.SecondBlock.Charpoly
public import ATG.SecondBlock.Energy
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# The actual block of a decoded singular matrix

Normalize a nonzero integral kernel vector. In the orthogonal complement
of that line the squared energy is exactly the original energy minus the
cost of the line and the squared norm of the first row off the diagonal.
-/

noncomputable section
namespace ATG.Second.Block

open Matrix Module Polynomial WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def vector (u : ι → ℤ) : EuclideanSpace ℝ ι := toLp 2 (fun i => (u i : ℝ))

def unit (u : ι → ℤ) : EuclideanSpace ℝ ι := ‖vector u‖⁻¹ • vector u

def operator (A : Matrix ι ι ℤ) : Module.End ℝ (EuclideanSpace ℝ ι) :=
  (A.map (fun z => (z:ℝ))).toEuclideanLin

omit [Fintype ι] [DecidableEq ι] in
theorem vector_ne {u : ι → ℤ} (hu : u ≠ 0) : vector u ≠ 0 := by
  intro h
  apply hu
  funext i
  have hi : (u i : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ ι => v i) h
  exact Int.cast_eq_zero.mp hi

omit [DecidableEq ι] in
theorem norm_unit {u : ι → ℤ} (hu : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vector_ne hu))]

theorem operator_vector (A : Matrix ι ι ℤ) (u : ι → ℤ) :
    operator A (vector u) = vector (A *ᵥ u) := by
  ext i
  change ∑ j, (A i j : ℝ) * (u j : ℝ) = ((∑ j, A i j * u j : ℤ) : ℝ)
  simp

theorem unit_eigen (d : ℤ) (A : Matrix ι ι ℤ) (u : ι → ℤ)
    (hk : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0) :
    operator A (unit u) = (-(d:ℝ)) • unit u := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk
  rw [unit, map_smul, operator_vector, eq_neg_of_add_eq_zero_right hk, smul_comm]
  have he : vector (-(d • u)) = (-(d:ℝ)) • vector u := by
    ext i
    change ((-(d * u i) : ℤ) : ℝ) = (-(d:ℝ)) * (u i:ℝ)
    simp
  rw [he]

theorem operator_charpoly (A : Matrix ι ι ℤ) :
    (operator A).charpoly = A.charpoly.map (Int.castRingHom ℝ) := by
  rw [operator, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    ← Matrix.charpoly_map]
  rfl

theorem operator_energy (A : Matrix ι ι ℤ) :
    energy (operator A) = (↑(∑ i, ∑ j, (A i j)^2) : ℝ) := by
  rw [operator, matrix_energy]
  simp

/-- All quantities needed in the spectral comparison, for the chosen
integral kernel direction. The energy cutoff is only used to bound S. -/
theorem matrix_data (d : ℤ) (A : Matrix ι ι ℤ) (u : ι → ℤ) (hu : u ≠ 0)
    (hk : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) :
    let e := unit u
    let T := operator A
    let S := (↑(∑ i, ∑ j, (A i j)^2) : ℝ) - (d:ℝ)^2
    ‖e‖ = 1 ∧ T e = (-(d:ℝ)) • e ∧
    S < (d:ℝ)^2 ∧ 0 ≤ w T e ∧
    (∀ x, ‖R T e x‖ ≤ ‖Y T e x‖) ∧
    (∑ i : Fin (finrank ℝ (H e)), ((Y T e).singularValues i)^2) = S ∧
    (∑ i : Fin (finrank ℝ (H e)), ((R T e).singularValues i)^2) = S - w T e ∧
    A.charpoly.map (Int.castRingHom ℝ) = (X + C (d:ℝ)) * (R T e).charpoly := by
  intro e T S
  have he : ‖e‖ = 1 := norm_unit hu
  have ha : T e = (-(d:ℝ)) • e := unit_eigen d A u hk
  have hy : energy (Y T e) = S := by
    rw [energy_Y _ he ha, show T = operator A from rfl, operator_energy]
  refine ⟨he,ha,?_,w_nonneg _ _,norm_R_le _ _,hy,?_,?_⟩
  · have h : (↑(∑ i, ∑ j, (A i j)^2) : ℝ) < 2*(d:ℝ)^2 := by exact_mod_cast hm
    unfold S
    linarith
  · exact (energy_R T he).trans (congrArg (fun x => x - w T e) hy)
  · exact (operator_charpoly A).symm.trans (charpoly T he ha)

/-- Produce the unit eigenvector directly from the singular decoded
matrix. The integral representative can be retained for arithmetic uses. -/
theorem singular_direction (d : ℤ) (A : Matrix ι ι ℤ)
    (hs : (d • (1 : Matrix ι ι ℤ) + A).det = 0) :
    ∃ u : ι → ℤ, u ≠ 0 ∧ (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0 ∧
      ‖unit u‖ = 1 ∧ operator A (unit u) = (-(d:ℝ)) • unit u := by
  obtain ⟨u,hu,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  exact ⟨u,hu,hk,norm_unit hu,unit_eigen d A u hk⟩

end ATG.Second.Block
