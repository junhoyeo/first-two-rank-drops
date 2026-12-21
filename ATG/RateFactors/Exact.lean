module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A length-three triangular factorization at a scalar matrix

Take every subdiagonal entry of the lower factor to be `-α`. Then the
middle product has only one nonzero entry in every row except the first,
and the signed shift closes the top right entry with the factor `2 ^ r`.
-/

namespace ATG.RateFactors

open Matrix Finset

variable {n : ℕ}

noncomputable def upper (α : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i = 0 then (α⁻¹)^j.val else if i = j then 1 else 0

noncomputable def lower (α : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i.val = j.val + 1 then -α else 0

noncomputable def tail (α : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i ≤ j then (α⁻¹)^(j.val - i.val) else 0

def shift (r : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => if i = Fin.last n then (if j = 0 then 2^r else 0)
    else if j.val = i.val + 1 then -1 else 0

theorem upper_unit (α : ℝ) :
    (upper (n := n) α).IsUpperTriangular ∧ ∀ i, upper (n := n) α i i = 1 := by
  constructor
  · intro i j hij
    change j < i at hij
    have h : i ≠ 0 := fun e => (not_lt_of_ge (Fin.zero_le j)) (e ▸ hij)
    simp [upper, h, ne_of_gt hij]
  · intro i
    by_cases h : i = 0 <;> simp [upper, h]

theorem lower_unit (α : ℝ) :
    (lower (n := n) α).IsLowerTriangular ∧ ∀ i, lower (n := n) α i i = 1 := by
  constructor
  · intro i j hij
    change i < j at hij
    have h : i.val ≠ j.val + 1 := by omega
    simp [lower, h, ne_of_lt hij]
  · intro i
    simp [lower]

theorem tail_unit (α : ℝ) :
    (tail (n := n) α).IsUpperTriangular ∧ ∀ i, tail (n := n) α i i = 1 := by
  constructor
  · intro i j hij
    change j < i at hij
    simp [tail, not_le.mpr hij]
  · intro i
    simp [tail]

private theorem lower_tail_zero (α : ℝ) (j : Fin (n+1)) :
    (lower (n:=n) α * tail (n:=n) α : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 j = (α⁻¹)^j.val := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [lower, tail]
  · intro i _ hi
    simp [lower, Ne.symm hi]

private theorem lower_tail_succ (α : ℝ) (ha : α ≠ 0) (i : Fin n) (j : Fin (n+1)) :
    (lower (n:=n) α * tail (n:=n) α : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i.succ j = if i.castSucc = j then -α else 0 := by
  have hne : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
  have hrow (k : Fin (n+1)) :
      lower α i.succ k = (if i.succ = k then 1 else 0) +
        (if i.castSucc = k then -α else 0) := by
    have he : i.succ.val = k.val + 1 ↔ i.castSucc = k := by simp [Fin.ext_iff]
    by_cases h : i.succ = k
    · subst k
      simp [lower, hne.symm]
    · simp only [lower, Matrix.of_apply, ite_eq_right h, he, zero_add]
  rw [Matrix.mul_apply]
  simp only [hrow, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rcases lt_trichotomy j i.castSucc with h | h | h
  · have h1 : ¬ i.succ ≤ j := by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    simp [tail, not_le.mpr h, h1, ne_of_gt h]
  · subst j
    have h1 : ¬ i.succ ≤ i.castSucc := by simp [Fin.le_def]
    simp [tail, h1]
  · have h1 : i.succ ≤ j := by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    have h2 : j.val - i.castSucc.val = (j.val - i.succ.val) + 1 := by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    simp only [tail, Matrix.of_apply, ite_eq_left h1, ite_eq_left h.le, h2, pow_succ,
      ite_eq_right (ne_of_lt h)]
    field_simp
    ring

private theorem middle_zero (α : ℝ) (ha : α ≠ 0) (j : Fin (n+1)) :
    (upper (n:=n) α * (lower (n:=n) α * tail (n:=n) α) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 j =
      if Fin.last n = j then (α⁻¹)^n else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, lower_tail_zero]
  simp only [lower_tail_succ α ha, upper, Matrix.of_apply, ↓reduceIte, Fin.val_zero, pow_zero,
    one_mul, Fin.val_succ, mul_ite, mul_zero]
  induction j using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last]
  | cast i =>
    simp only [Fin.castSucc_inj, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      ite_eq_right (Fin.castSucc_ne_last i).symm, Fin.val_castSucc, pow_succ]
    field_simp
    ring

private theorem middle_succ (α : ℝ) (ha : α ≠ 0) (i : Fin n) (j : Fin (n+1)) :
    (upper (n:=n) α * (lower (n:=n) α * tail (n:=n) α) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i.succ j = if i.castSucc = j then -α else 0 := by
  rw [Matrix.mul_apply]
  simp only [upper, Matrix.of_apply, ite_eq_right (Fin.succ_ne_zero i), ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte, lower_tail_succ α ha]

theorem exact_product (r : ℕ) (α : ℝ) (ha : α ≠ 0) (hpow : α^(n+1) = (2:ℝ)^r) :
    upper α * (lower (n:=n) α * tail (n:=n) α) * (Int.castRingHom ℝ).mapMatrix (shift (n := n) r) =
      α • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  induction i using Fin.cases with
  | zero =>
    simp only [middle_zero α ha, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, shift, Matrix.of_apply]
    by_cases hj : j = 0
    · subst j
      simp only [↓reduceIte, Int.cast_pow, Int.cast_ofNat, ← hpow, pow_succ, mul_one]
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    · simp [hj, Ne.symm hj]
  | succ i =>
    have he : j.val = i.castSucc.val + 1 ↔ i.succ = j := by simp [Fin.ext_iff, eq_comm]
    simp only [middle_succ α ha, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, shift, Matrix.of_apply,
      ite_eq_right (Fin.castSucc_ne_last i), he]
    by_cases hj : i.succ = j <;> simp [hj]

end ATG.RateFactors
