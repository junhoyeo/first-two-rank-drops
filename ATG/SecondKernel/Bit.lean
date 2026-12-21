module

public import ATG.Smith.Frame
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# A second lifted direction off the primitive kernel line

An odd scalar left inverse separates two modular kernel vectors. Among the
two separating rows and their difference one is even on u but odd on one
of the witnesses. A Bézout row then makes the evaluation on u exactly zero.
-/

namespace ATG.Second
open Matrix

variable {ι : Type*} [Fintype ι]

theorem bit_frame (u : ι → ℤ) (hu : ∃ a, u ⬝ᵥ a = 1) (M : Matrix ι ι ℤ)
    (p : ℕ) (hc : 2 ≤ smithCount p M) :
    ∃ x y : ι → ℤ, M *ᵥ x = (2:ℤ)^p • y ∧
      ∃ L : (ι → ℤ) →ₗ[ℤ] ℤ, L u = 0 ∧ Odd (L x) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨x, hx, hi⟩ := (smithCount_iff_frame p M 2).mp hc
  let X : Matrix ι (Fin 2) ℤ := Matrix.of fun i j => x j i
  obtain ⟨d, hd, J, hJ⟩ := smith_odd_left_inverse X hi
  have h₀ : J 0 ⬝ᵥ x 0 = d := by
    change (J * X) 0 0 = d
    simp [hJ]
  have h₁ : J 1 ⬝ᵥ x 1 = d := by
    change (J * X) 1 1 = d
    simp [hJ]
  have h₁₀ : J 1 ⬝ᵥ x 0 = 0 := by
    change (J * X) 1 0 = 0
    simp [hJ]
  have hex : ∃ r : Fin 2, ∃ w : ι → ℤ, Even (w ⬝ᵥ u) ∧ Odd (w ⬝ᵥ x r) := by
    by_cases h : Even (J 0 ⬝ᵥ u)
    · exact ⟨0, J 0, h, h₀.symm ▸ hd⟩
    by_cases h' : Even (J 1 ⬝ᵥ u)
    · exact ⟨1, J 1, h', h₁.symm ▸ hd⟩
    refine ⟨0, J 0 - J 1, ?_, ?_⟩
    · rw [sub_dotProduct, Int.even_sub]
      exact iff_of_false h h'
    · rwa [sub_dotProduct, h₀, h₁₀, sub_zero]
  obtain ⟨r,w,hw,hw'⟩ := hex
  choose y hy using hx r
  refine ⟨x r, y, funext hy, dotProductBilin ℤ ℤ (w - (w ⬝ᵥ u) • a), ?_, ?_⟩
  · change (w - (w ⬝ᵥ u) • a) ⬝ᵥ u = 0
    rw [sub_dotProduct, smul_dotProduct, dotProduct_comm a, ha, smul_eq_mul, mul_one, sub_self]
  · change Odd ((w - (w ⬝ᵥ u) • a) ⬝ᵥ x r)
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, Int.odd_sub]
    exact iff_of_true hw' (Int.even_mul.mpr (.inl hw))

end ATG.Second
