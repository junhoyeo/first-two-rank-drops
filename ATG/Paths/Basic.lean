module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Signed directed paths

A single embedding of all vertices records both simplicity of each path and
pairwise disjointness of the paths. Unused coordinates are permitted.
-/

namespace ATG

/-- Exactly k disjoint directed paths of length t, with entries ±1. -/
def SignedPaths {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k t : ℕ) : Prop :=
  ∃ f : (Fin k × Fin (t+1)) ↪ Fin n,
    (∀ (r : Fin k) (j : Fin t), (A (f (r, Fin.castSucc j)) (f (r, Fin.succ j)))^2 = 1) ∧
    (∀ i l, A i l ≠ 0 → ∃ (r : Fin k) (j : Fin t),
      f (r, Fin.castSucc j) = i ∧ f (r, Fin.succ j) = l)

/-- A signed path of length t needs t+1 distinct vertices. -/
theorem SignedPaths.dimension {n k t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : SignedPaths A k t) : k * (t+1) ≤ n := by
  obtain ⟨f, _⟩ := h
  simpa using Fintype.card_le_of_injective f f.injective

end ATG
