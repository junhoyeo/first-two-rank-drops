module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
## From a modular null vector to a genuinely singular lift

Normalize one coordinate to one modulo the modulus, make it exactly one,
and correct just the corresponding column. No size bound is imposed on wraps.
-/

namespace ATG
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lift_of_odd_kernel (p : ℕ) (C : Matrix ι ι ℤ) (x : ι → ℤ)
    (hx : ∀ i, (2 : ℤ)^p ∣ (C *ᵥ x) i) (j : ι) (hj : Odd (x j)) :
    ∃ K : Matrix ι ι ℤ, (C + (2 : ℤ)^p • K).det = 0 := by
  let N := (2:ℤ)^p
  obtain ⟨a,b,hab⟩ := (show IsCoprime (x j) N from hj.isCoprime_two.pow_right)
  let u : ι → ℤ := Pi.single j b
  let y := a • x + N • u
  have hy : y j = 1 := by
    simpa [y, u, mul_comm N b] using hab
  have hdiv : ∀ i, N ∣ (C *ᵥ y) i := by
    intro i
    unfold y
    rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hx i) a) (dvd_mul_right N _)
  choose v hv using hdiv
  let K : Matrix ι ι ℤ := Matrix.of fun i l => if l = j then -v i else 0
  refine ⟨K, Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, ?_, ?_⟩⟩
  · intro he
    simp [he] at hy
  · rw [add_mulVec, smul_mulVec]
    funext i
    have hK : (K *ᵥ y) i = -v i := by simp [K, mulVec, dotProduct, ite_mul, hy]
    change (C *ᵥ y) i + N * (K *ᵥ y) i = 0
    rw [hv i, hK, mul_neg, add_neg_cancel]

theorem odd_lift (p : ℕ) (C : Matrix ι ι ℤ)
    (hdet : (2 : ℤ)^p ∣ C.det) (hodd : ∃ i j, Odd (C.adjugate i j)) :
    ∃ K : Matrix ι ι ℤ, (C + (2 : ℤ)^p • K).det = 0 := by
  obtain ⟨i,j,hij⟩ := hodd
  apply lift_of_odd_kernel p C (fun l => C.adjugate l j) _ i hij
  intro l
  change (2 : ℤ)^p ∣ (C * C.adjugate) l j
  rw [mul_adjugate, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left hdet _

end ATG
