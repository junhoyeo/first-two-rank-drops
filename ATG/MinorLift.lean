module

public import ATG.MinorLift.Detection

@[expose] public section

/-!
# Capacity of a matrix whose nonzero minors are powers of the grid scale

The proof chooses a minor by its order and its size and uses Cramer's
rule modulo a power of two. No classification of integral matrices is
needed.
-/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each independent binary solution lifting to modulus 2^(b+q) costs
at least t+1 coordinates when all minors are signed powers of 2^b. -/
theorem minor_lift_bound (C : Matrix ι ι ℤ) (b q t h : ℕ)
    (_hb : 0 < b) (ht : b*t < b+q) (hh : h ≤ smithCount (b+q) C)
    (hdet : |C.det| = ((2 : ℤ)^b)^(Fintype.card ι))
    (hall : ∀ k : ℕ, ∀ r c : Fin k ↪ ι, (C.submatrix r c).det ≠ 0 →
      ∃ j : ℕ, |(C.submatrix r c).det| = ((2 : ℤ)^b)^j) :
    h * (t + 1) ≤ Fintype.card ι := by
  obtain ⟨s⟩ := MinorLift.select C b q t ht hdet hall
  have hk : s.k + h ≤ Fintype.card ι := (Nat.add_le_add_left hh s.k).trans s.card_bound
  have hle := Nat.mul_le_mul_right (t+1) hk
  rw [Nat.add_mul, Nat.mul_add (Fintype.card ι), Nat.mul_one] at hle
  have := s.cost
  omega

/-- At equality for one binary direction, there is a unit minor of
codimension one. -/
theorem minor_lift_unit (C : Matrix ι ι ℤ) (b q t : ℕ)
    (_hb : 0 < b) (ht : b*t < b+q) (hh : 1 ≤ smithCount (b+q) C)
    (hdet : |C.det| = ((2 : ℤ)^b)^(Fintype.card ι))
    (hall : ∀ k : ℕ, ∀ r c : Fin k ↪ ι, (C.submatrix r c).det ≠ 0 →
      ∃ j : ℕ, |(C.submatrix r c).det| = ((2 : ℤ)^b)^j)
    (hv : Fintype.card ι = t+1) :
    ∃ r c : Fin t ↪ ι, |(C.submatrix r c).det| = 1 := by
  obtain ⟨s⟩ := MinorLift.select C b q t ht hdet hall
  have hk : s.k ≤ t := by have := s.card_bound; omega
  have hcost := s.cost
  rw [hv, Nat.mul_comm (t+1) t] at hcost
  have he : s.k = t := by
    apply le_antisymm hk
    exact (Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans hcost) (by omega : 0 < t+1))
  have hj : s.j = 0 := by rw [he] at hcost; omega
  have hval := s.value
  rw [hj, pow_zero] at hval
  rw [← he]
  exact ⟨s.r, s.c, hval⟩

end ATG
