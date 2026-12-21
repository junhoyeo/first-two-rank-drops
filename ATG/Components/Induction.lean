module

public import ATG.Components.Split

@[expose] public section

/-!
# Splitting by the support of the error

Use a nonconstant two-colouring to exhibit a simultaneous block decomposition.
The smaller support components have nonsingular shifted matrices whenever
the original shifted matrix is nonsingular.
-/

namespace ATG.Support

open Matrix

universe u

private theorem split_aux (b q t : ℕ)
    (base : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A : Matrix ι ι ℤ), Connected A →
      ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0 → Estimate b q t A)
    (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ),
    Fintype.card ι ≤ n → ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0 →
    Estimate b q t A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι hfin hdec A hcard hn
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      have hz := smithCount_le_card (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)
      rw [Fintype.card_eq_zero, Nat.le_zero] at hz
      unfold Estimate
      rw [hz]
      simp
    | inr hnon =>
      by_cases hc : Connected A
      · exact base A hc hn
      unfold Connected at hc
      push Not at hc
      obtain ⟨c, he, i, j, hij⟩ := hc
      let p : ι → Prop := fun l => c l = c i
      let _ : DecidablePred p := fun l => inferInstanceAs (Decidable (c l = c i))
      let L := { l // p l }
      let R := { l // ¬p l }
      let e : L ⊕ R ≃ ι := Equiv.sumCompl p
      let B : Matrix L L ℤ := A.submatrix Subtype.val Subtype.val
      let C : Matrix R R ℤ := A.submatrix Subtype.val Subtype.val
      have heq : A.submatrix e e = fromBlocks B 0 0 C := by
        ext x y
        cases x with
        | inl x =>
          cases y with
          | inl y => rfl
          | inr y =>
            change A x.val y.val = 0
            by_contra hxy
            exact y.property ((he x.val y.val hxy).symm.trans x.property)
        | inr x =>
          cases y with
          | inr y => rfl
          | inl y =>
            change A x.val y.val = 0
            by_contra hxy
            exact x.property ((he x.val y.val hxy).trans y.property)
      have hdet := Matrix.det_submatrix_equiv_self e
        ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)
      rw [shifted_submatrix, heq, shifted_blocks, Matrix.det_fromBlocks_zero₂₁] at hdet
      rw [← hdet] at hn
      have htot := Fintype.card_congr e
      rw [Fintype.card_sum] at htot
      have hl : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩
      have hr : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨⟨j, Ne.symm hij⟩⟩
      apply Estimate.of_submatrix e
      rw [heq]
      exact Estimate.blocks
        (ih (Fintype.card L) (by omega) B le_rfl (left_ne_zero_of_mul hn))
        (ih (Fintype.card R) (by omega) C le_rfl (right_ne_zero_of_mul hn))

/-- Any connected-support proof of the estimate extends to all finite square
matrices whose shifted determinant is nonzero, including the empty matrix. -/
theorem assemble (b q t : ℕ)
    (base : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A : Matrix ι ι ℤ), Connected A →
      ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0 → Estimate b q t A)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hn : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0) : Estimate b q t A :=
  split_aux b q t base (Fintype.card ι) A le_rfl hn

end ATG.Support
