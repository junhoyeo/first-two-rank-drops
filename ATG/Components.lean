module

public import ATG.Components.Induction
public import ATG.Paths.Basic
public import ATG.Paths.Unit

@[expose] public section

/-!
# Equality on an arbitrary support

Once every component is at equality, every row has energy at most one.
The lifted binary solutions then recover the signed path family globally.
-/

namespace ATG

/-- Transfer the connected case to any matrix with nonsingular decoded
shift. The requested deficit may be smaller than the binary dimension. -/
theorem assembled_paths {n : ℕ} (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (base : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (B : Matrix ι ι ℤ), Support.Connected B →
      ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + B).det ≠ 0 → Support.Estimate b q t B)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : ((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A)) :
    (k : ℤ) * t ≤ (∑ i, ∑ j, (A i j)^2) ∧
      ((∑ i, ∑ j, (A i j)^2) = (k : ℤ) * t → SignedPaths A k t) := by
  obtain ⟨hle, he⟩ := Support.assemble b q t base A hn
  have hmul := (Int.ofNat_le.mpr (Nat.mul_le_mul_right t hr))
  rw [Nat.cast_mul] at hmul
  refine ⟨hmul.trans hle, fun heq => ?_⟩
  exact unit_paths b q k t hb ht A hr (he (le_antisymm (heq.le.trans hmul) hle)) heq

end ATG
