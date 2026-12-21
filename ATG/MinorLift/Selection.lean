module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An extremal minor

Select the least order k admitting a nonzero minor of size d^j with
v t + j ≤ k (t + 1), then minimize j. The full determinant is a
candidate. Smaller minors pay a strict penalty, which gives the extra
factor of two in the cofactor estimate.
-/

namespace ATG.MinorLift

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A selected minor together with the divisibilities needed for Cramer’s rule. -/
structure Selected (C : Matrix ι ι ℤ) (b q t : ℕ) where
  k : ℕ
  j : ℕ
  r : Fin k ↪ ι
  c : Fin k ↪ ι
  cost : Fintype.card ι * t + j ≤ k * (t + 1)
  value : |(C.submatrix r c).det| = ((2 : ℤ)^b)^j
  minor : ∀ c' : Fin k ↪ ι, ((2 : ℤ)^b)^j ∣ (C.submatrix r c').det
  cofactor : ∀ i l, 2 * ((2 : ℤ)^b)^j ∣
    (C.submatrix r c).adjugate i l * (2 : ℤ)^(b+q)

theorem select (C : Matrix ι ι ℤ) (b q t : ℕ) (ht : b*t < b+q)
    (hdet : |C.det| = ((2 : ℤ)^b)^(Fintype.card ι))
    (hall : ∀ k : ℕ, ∀ r c : Fin k ↪ ι, (C.submatrix r c).det ≠ 0 →
      ∃ j : ℕ, |(C.submatrix r c).det| = ((2 : ℤ)^b)^j) :
    Nonempty (Selected C b q t) := by
  classical
  let P := fun k j : ℕ => Fintype.card ι * t + j ≤ k * (t + 1) ∧
    ∃ r c : Fin k ↪ ι, |(C.submatrix r c).det| = ((2 : ℤ)^b)^j
  have hstart : ∃ k, ∃ j, P k j := by
    let e := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, Fintype.card ι, ?_, e.toEmbedding, e.toEmbedding, ?_⟩
    · rw [Nat.mul_add, Nat.mul_one]
    · change |(C.submatrix e e).det| = _
      rwa [det_submatrix_equiv_self]
  let k := Nat.find hstart
  have hk : ∃ j, P k j := Nat.find_spec hstart
  let j := Nat.find hk
  have hmin (k' j' : ℕ) (hp : P k' j') : k ≤ k' := Nat.find_min' hstart ⟨j', hp⟩
  have hj (j' : ℕ) (hp : P k j') : j ≤ j' := Nat.find_min' hk hp
  obtain ⟨hcost, r, c, hvalue⟩ := (show P k j from Nat.find_spec hk)
  refine ⟨⟨k, j, r, c, hcost, hvalue, ?_, ?_⟩⟩
  · intro c'
    by_cases hz : (C.submatrix r c').det = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨l, hl⟩ := hall k r c' hz
    have hjl : j ≤ l := by
      by_contra! h
      exact h.not_ge (hj l ⟨by omega, r, c', hl⟩)
    rw [← dvd_abs, hl]
    exact pow_dvd_pow _ hjl
  · intro i l
    obtain _ | a := k
    · exact Fin.elim0 i
    rw [adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix, mul_assoc]
    apply dvd_mul_of_dvd_right
    let r' := l.succAboveEmb.trans r
    let c' := i.succAboveEmb.trans c
    change 2 * ((2 : ℤ)^b)^j ∣ (C.submatrix r' c').det * (2 : ℤ)^(b+q)
    by_cases hz : (C.submatrix r' c').det = 0
    · rw [hz, zero_mul]; exact dvd_zero _
    obtain ⟨u, hu⟩ := hall a r' c' hz
    have hsmall : a * (t+1) < Fintype.card ι * t + u := by
      by_contra! h
      exact (Nat.lt_succ_self a).not_ge (hmin a u ⟨h, r', c', hu⟩)
    rw [Nat.succ_mul] at hcost
    have huj : j ≤ u + t := by omega
    have he := Nat.mul_le_mul_left b huj
    rw [Nat.mul_add] at he
    rw [← dvd_abs, abs_mul, hu, abs_of_pos (show 0 < (2 : ℤ)^(b+q) by positivity),
      ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    exact pow_dvd_pow _ (by omega)

end ATG.MinorLift
