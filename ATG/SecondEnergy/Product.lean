module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# The product of the nonzero eigenvalues of an integral Gram matrix

Remove the full power of X from its characteristic polynomial. Up to sign,
the surviving constant coefficient is the product of the nonzero roots.
-/

namespace ATG.Second

open Matrix Finset Polynomial

variable {ι : Type*} [Fintype ι]

/-- The product of the nonzero entries of a nonnegative list of roots of a
monic integral polynomial is at least one, including the empty product. -/
theorem nonzero_root_product (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (P : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = ∏ i, (X - C (f i))) :
    1 ≤ ∏ i ∈ univ.filter (fun i => f i ≠ 0), f i := by
  let s := univ.filter (fun i => f i ≠ 0)
  let z := univ.filter (fun i => ¬ f i ≠ 0)
  have hz : (∏ i ∈ z, (X - C (f i))) = (X : ℝ[X])^z.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [not_not.mp (mem_filter.mp hi).2, map_zero, sub_zero]
  have he : P.map (Int.castRingHom ℝ) = (∏ i ∈ s, (X - C (f i))) * X^z.card := by
    rw [hP, ← hz]
    exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff (0 + z.card)) he
  simp only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_mul_X_pow,
    Polynomial.coeff_zero_prod, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub] at hc
  have hpos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi =>
    (hf i).lt_of_ne (mem_filter.mp hi).2.symm
  have habs : (↑|(P.coeff (0 + z.card))| : ℝ) = ∏ i ∈ s, f i := by
    rw [Int.cast_abs, hc, Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [abs_neg, abs_of_nonneg (hf i)]
  rw [← habs] at hpos
  change 1 ≤ ∏ i ∈ s, f i
  rw [← habs]
  have hnat : (0:ℤ) < |P.coeff (0+z.card)| := by exact_mod_cast hpos
  exact_mod_cast (show (1:ℤ) ≤ |P.coeff (0+z.card)| by omega)

/-- The characteristic polynomial of an integral positive semidefinite
matrix has an integral first nonzero coefficient. -/
theorem gram_product [DecidableEq ι] (G : Matrix ι ι ℤ)
    (h : (G.map (Int.castRingHom ℝ)).PosSemidef) :
    1 ≤ ∏ i ∈ univ.filter (fun i => h.isHermitian.eigenvalues i ≠ 0),
      h.isHermitian.eigenvalues i := by
  apply nonzero_root_product _ h.eigenvalues_nonneg G.charpoly
  rw [← Matrix.charpoly_map, h.isHermitian.charpoly_eq]
  simp

end ATG.Second
