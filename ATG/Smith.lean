module

public import ATG.Smith.Blocks
public import ATG.Smith.Detect
public import ATG.Smith.Determinant

@[expose] public section

/-!
# Corank of an integral lift modulo a power of two

The proof uses the dimension of a binary vector space instead of constructing
the Smith factors. The criterion is also valid when the matrix is singular or
empty and when the modulus is one.
-/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι]

/-- A rank loss of at least `k` is possible exactly when the reductions of
the integral solutions modulo `2 ^ p` span at least `k` binary dimensions. -/
theorem smith_iff (p : ℕ) (C : Matrix ι ι ℤ) (k : ℕ) :
    (∃ K : Matrix ι ι ℤ, ((C + ((2 : ℤ)^p) • K).map (fun z => (z : ℝ))).rank + k ≤
      Fintype.card ι) ↔ k ≤ smithCount p C := by
  refine ⟨?_, smith_exists_lift p C k⟩
  rintro ⟨K,hK⟩
  exact Nat.le_of_add_le_add_left (hK.trans (smithCount_bound p C K))

theorem smith_frame_iff (p : ℕ) (C : Matrix ι ι ℤ) (k : ℕ) :
    (∃ K : Matrix ι ι ℤ, ((C + ((2 : ℤ)^p) • K).map (fun z => (z : ℝ))).rank + k ≤
      Fintype.card ι) ↔
    ∃ x : Fin k → ι → ℤ, (∀ a i, (2 : ℤ)^p ∣ (C *ᵥ x a) i) ∧
      LinearIndependent (ZMod 2) (fun a i => (x a i : ZMod 2)) :=
  (smith_iff p C k).trans (smithCount_iff_frame p C k)

/-- The minimum is attained by an integral correction, including when
corrections with no respect for the original block structure are allowed. -/
theorem smith_min_rank (p : ℕ) (C : Matrix ι ι ℤ) :
    IsLeast (Set.range fun K : Matrix ι ι ℤ =>
      ((C + ((2 : ℤ)^p) • K).map (fun z => (z : ℝ))).rank)
      (Fintype.card ι - smithCount p C) := by
  constructor
  · obtain ⟨K,hK⟩ := smith_exists_lift p C _ le_rfl
    refine ⟨K, ?_⟩
    exact Nat.eq_sub_of_add_eq (Nat.le_antisymm hK (smithCount_bound p C K))
  · rintro _ ⟨K,rfl⟩
    exact Nat.sub_le_iff_le_add.mpr (smithCount_bound p C K)

end ATG
