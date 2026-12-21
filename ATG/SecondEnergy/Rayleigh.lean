module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Rayleigh bound in entrywise coordinates

For a real unit vector, its squared image norm under a matrix is a convex
combination of the eigenvalues of the Gram matrix.
-/

namespace ATG.Second

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem rayleigh_weights {G : Matrix ι ι ℝ} (h : G.IsHermitian) (x : ι → ℝ)
    (hx : ∑ i, (x i)^2 = 1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, w i * h.eigenvalues i := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let y := Uᵀ *ᵥ x
  have hU : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hy : y ⬝ᵥ y = 1 := by
    change y ⬝ᵥ (Uᵀ *ᵥ x) = 1
    rw [Matrix.dotProduct_transpose_mulVec]
    unfold y
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hx
  have hG : G = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using h.spectral_theorem
  refine ⟨fun i => (y i)^2, fun _ => sq_nonneg _, by simpa [dotProduct, sq] using hy, ?_⟩
  conv_lhs => rw [hG]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  change y ⬝ᵥ (diagonal h.eigenvalues *ᵥ y) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

theorem rayleigh_eigenvalue {G : Matrix ι ι ℝ} (h : G.IsHermitian) (x : ι → ℝ)
    (hx : ∑ i, (x i)^2 = 1) :
    ∃ i, x ⬝ᵥ (G *ᵥ x) ≤ h.eigenvalues i := by
  obtain ⟨w, hw, hsum, he⟩ := rayleigh_weights h x hx
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! hn
    have hz : ∀ i, w i = 0 := fun i => le_antisymm (hn i) (hw i)
    simp [hz] at hsum
  by_contra! ht
  have hlt : (∑ i, w i * h.eigenvalues i) < ∑ i, w i * (x ⬝ᵥ (G *ᵥ x)) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ht i).le (hw i))
      ⟨j, mem_univ _, mul_lt_mul_of_pos_left (ht j) hj⟩
  rw [← Finset.sum_mul, hsum, one_mul, he] at hlt
  exact lt_irrefl _ hlt

theorem gram_rayleigh (E : Matrix κ ι ℝ) (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    ∃ i, (∑ j, ((E *ᵥ x) j)^2) ≤ (Matrix.isHermitian_conjTranspose_mul_self E).eigenvalues i := by
  obtain ⟨i, hi⟩ := rayleigh_eigenvalue (Matrix.isHermitian_conjTranspose_mul_self E) x hx
  refine ⟨i, ?_⟩
  have he : x ⬝ᵥ ((Eᴴ * E) *ᵥ x) = ∑ j, ((E *ᵥ x) j)^2 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
    simp only [dotProduct, sq]
  rwa [← he]

end ATG.Second
