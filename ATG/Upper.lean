module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A singular lift with the claimed error

All matrices are scaled by the grid denominator. The cycle is signed so
that the entries of its kernel vector are the consecutive powers of `d`.
-/

namespace ATG

open Matrix Finset

/-- For a grid denominator `d` and wrap spacing `M`, close a chain of
`t` unit errors by an invisible multiple of `d * M`. When this costs more
than deleting a diagonal entry, use the deletion instead. -/
theorem attain (d M t n : ℕ) (_hd : 0 < d) (hM : M ∣ d ^ t) (hn : t < n) :
    ∃ A K : Matrix (Fin n) (Fin n) ℤ,
      ((d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((d : ℤ) * (M : ℤ)) • K).det = 0 ∧
      (∑ i, ∑ j, (A i j) ^ 2) = (min (d ^ 2) t : ℕ) := by
  let o : Fin n := ⟨0, by omega⟩
  by_cases hc : d ^ 2 ≤ t
  · let A : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => if i = o then (if j = o then -(d : ℤ) else 0) else 0
    refine ⟨A, 0, det_eq_zero_of_row_eq_zero o ?_, ?_⟩
    · intro j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.zero_apply, mul_zero, add_zero]
      by_cases h : j = o
      · subst j
        simp [A]
      · simp [A, h, Ne.symm h]
    · simp [A, min_eq_left hc, ite_pow]
  · obtain ⟨r, hr⟩ := hM
    let last : Fin n := ⟨t, hn⟩
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      if h : i.val < t then
        if j = (⟨i.val + 1, by omega⟩ : Fin n) then -1 else 0
      else 0
    let K : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      if i = last then (if j = o then -(r : ℤ) else 0) else 0
    let v : Fin n → ℤ := fun i => if i.val ≤ t then (d : ℤ) ^ i.val else 0
    have vo : v o = 1 := by simp [v, o]
    refine ⟨A, K, Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩, ?_⟩
    · intro hv
      simp [hv] at vo
    · rw [add_mulVec, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec]
      funext i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy i.val t with hi | hi | hi
      · have hne : i ≠ last := by intro he; subst i; exact lt_irrefl _ hi
        have hp : i.val + 1 ≤ t := hi
        simp [Matrix.mulVec, dotProduct, A, K, hi, hne, v, hp, hi.le,
          pow_succ, mul_comm]
      · have he : i = last := Fin.ext hi
        subst i
        have hp : (d : ℤ) ^ t = (M : ℤ) * r := by exact_mod_cast hr
        have hK : (K *ᵥ v) last = -(r : ℤ) := by
          simp [Matrix.mulVec, dotProduct, K, ite_mul, vo]
        rw [hK]
        simp [Matrix.mulVec, dotProduct, A, last, v, hp]
        ring
      · have hne : i ≠ last := by intro he; subst i; exact lt_irrefl _ hi
        simp [Matrix.mulVec, dotProduct, A, K, hne, v, not_le.mpr hi, not_lt.mpr hi.le]
    · have hrow (i : Fin n) : (∑ j, (A i j) ^ 2) = if i < last then 1 else 0 := by
        by_cases h : i.val < t
        · have hl : i < last := h
          simp [A, h, hl, ite_pow]
        · have hl : ¬ i < last := h
          simp [A, h, hl]
      simp only [hrow, Finset.sum_boole, min_eq_right (le_of_not_ge hc)]
      have hset : Finset.univ.filter (fun i => i < last) = Finset.Iio last := by
        ext i
        simp
      rw [hset, Fin.card_Iio]

end ATG
