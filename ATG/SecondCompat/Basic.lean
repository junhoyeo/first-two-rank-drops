module

public import ATG.SecondKernel.Pair
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # The rational invariant hyperplane cut out by the left kernel row -/

namespace ATG.Second.Compat

open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable abbrev W (v : ι → ℤ) : Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (dotProductBilin ℚ ℚ (fun i => (v i : ℚ)))

omit [DecidableEq ι] in
theorem mem_W (v y : ι → ℤ) : (fun i => (y i : ℚ)) ∈ W v ↔ v ⬝ᵥ y = 0 := by
  let f := algebraMap ℤ ℚ
  change (f ∘ v) ⬝ᵥ (f ∘ y) = 0 ↔ _
  rw [← f.map_dotProduct]
  exact Int.cast_eq_zero

theorem left_eigen (d : ℤ) (A : Matrix ι ι ℤ) (v : ι → ℤ)
    (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0) (x : ι → ℚ) :
    (fun i => (v i : ℚ)) ⬝ᵥ (A.map (algebraMap ℤ ℚ)).mulVecLin x =
      -(d:ℚ) * ((fun i => (v i : ℚ)) ⬝ᵥ x) := by
  rw [vecMul_add, Matrix.vecMul_smul, vecMul_one] at hl
  let f := algebraMap ℤ ℚ
  have h : (f ∘ v) ᵥ* A.map f = -(d:ℚ) • (f ∘ v) := by
    funext i
    rw [← f.map_vecMul, eq_neg_of_add_eq_zero_right hl]
    simp [f]
  change (f ∘ v) ⬝ᵥ A.map f *ᵥ x = _
  rw [dotProduct_mulVec, h, smul_dotProduct]
  rfl

theorem invariant (d : ℤ) (A : Matrix ι ι ℤ) (v : ι → ℤ)
    (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0) :
    W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin := by
  intro x hx
  change (fun i => (v i : ℚ)) ⬝ᵥ x = 0 at hx
  change (fun i => (v i : ℚ)) ⬝ᵥ (A.map (algebraMap ℤ ℚ)).mulVecLin x = 0
  rw [left_eigen d A v hl, hx, mul_zero]

omit [DecidableEq ι] in
theorem codim_one (u v : ι → ℤ) (hc : v ⬝ᵥ u ≠ 0) :
    finrank ℚ (W v) + 1 = Fintype.card ι := by
  let L := dotProductBilin ℚ ℚ (fun i => (v i : ℚ))
  have hs : Function.Surjective L := by
    intro z
    let x := fun i => (u i : ℚ)
    have hx : L x ≠ 0 := fun h => hc ((mem_W v u).mp h)
    exact ⟨(z / L x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, finrank_pi, add_comm] at he
  exact he

end ATG.Second.Compat
