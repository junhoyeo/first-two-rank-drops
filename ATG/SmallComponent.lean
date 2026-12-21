module

public import ATG.Components.Split

@[expose] public section

/-!
# One rank loss is witnessed by a single connected component

The diagonal shift and the binary dimension respect simultaneous
permutations. The squared grid cost and the binary dimension both
add across blocks. No nonsingularity assumption is required.
-/

namespace ATG
open Matrix Support

private theorem cost_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (e : κ ≃ ι) : cost (A.submatrix e e) = cost A := by
  simp only [cost, Matrix.submatrix_apply]
  rw [← e.sum_comp (fun i => ∑ j, (A i j).natAbs ^ 2)]
  exact Finset.sum_congr rfl fun i _ => e.sum_comp (fun j => (A (e i) j).natAbs ^ 2)

private theorem cost_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    cost (fromBlocks A 0 0 B) = cost A + cost B := by
  simp [cost, Fintype.sum_sum_type]

private theorem connected_equiv {ι κ : Type*} (A : Matrix ι ι ℤ) (e : κ ≃ ι)
    (hc : Connected A) : Connected (A.submatrix e e) := by
  intro f hf i j
  have he : ∀ a b, A a b ≠ 0 → (f ∘ e.symm) a = (f ∘ e.symm) b := by
    intro a b hab
    exact hf (e.symm a) (e.symm b) (by simpa using hab)
  simpa using hc (f ∘ e.symm) he (e i) (e j)

private theorem component_aux (b q n : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ),
      Fintype.card ι ≤ n →
      1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ Fintype.card ι ∧ ∃ B : Matrix (Fin s) (Fin s) ℤ,
        Connected B ∧ 1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin s) (Fin s) ℤ) + B) ∧
          cost B ≤ cost A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι hfin hdec A hcard h
    by_cases hc : Connected A
    · let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, h.trans (smithCount_le_card _ _), le_rfl,
        A.submatrix e e, connected_equiv A e hc, ?_, (cost_equiv A e).le⟩
      rw [← shifted_submatrix, smithCount_submatrix_equiv]
      exact h
    unfold Connected at hc
    push Not at hc
    obtain ⟨f, hf, i, j, hij⟩ := hc
    let p : ι → Prop := fun x => f x = f i
    let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (f x = f i))
    let L := {x // p x}
    let R := {x // ¬ p x}
    let e : L ⊕ R ≃ ι := Equiv.sumCompl p
    let B : Matrix L L ℤ := A.submatrix Subtype.val Subtype.val
    let C : Matrix R R ℤ := A.submatrix Subtype.val Subtype.val
    have he : A.submatrix e e = fromBlocks B 0 0 C := by
      ext x y
      cases x with
      | inl x =>
        cases y with
        | inl y => rfl
        | inr y =>
          change A x.val y.val = 0
          by_contra hxy
          exact y.property ((hf x.val y.val hxy).symm.trans x.property)
      | inr x =>
        cases y with
        | inr y => rfl
        | inl y =>
          change A x.val y.val = 0
          by_contra hxy
          exact x.property ((hf x.val y.val hxy).trans y.property)
    have hsum := Fintype.card_congr e
    rw [Fintype.card_sum] at hsum
    have hl : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
    have hr : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨⟨j,Ne.symm hij⟩⟩
    have hcost := cost_equiv A e
    rw [he, cost_sum] at hcost
    rw [← smithCount_submatrix_equiv _ _ e, shifted_submatrix, he,
      shifted_blocks, smithCount_fromBlocks] at h
    by_cases hb : 1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix L L ℤ) + B)
    · obtain ⟨s, hs, hsl, D, hd, hn, hD⟩ := ih (Fintype.card L) (by omega) B le_rfl hb
      exact ⟨s, hs, by omega, D, hd, hn, by omega⟩
    · obtain ⟨s, hs, hsr, D, hd, hn, hD⟩ := ih (Fintype.card R) (by omega) C le_rfl (by omega)
      exact ⟨s, hs, by omega, D, hd, hn, by omega⟩

/-- Extract a nonempty connected block with a rank loss and no greater cost. -/
theorem small_component {n : ℕ} (b q : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : 1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A)) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ ∃ B : Matrix (Fin s) (Fin s) ℤ,
      Connected B ∧ 1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin s) (Fin s) ℤ) + B) ∧
        cost B ≤ cost A := by
  simpa only [Fintype.card_fin] using component_aux b q n A (Fintype.card_fin n).le h

/-- Padding by zero residuals preserves cost and a possible rank loss. -/
theorem small_pad {s n : ℕ} (b q : ℕ) (hs : s ≤ n) (B : Matrix (Fin s) (Fin s) ℤ)
    (h : 1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin s) (Fin s) ℤ) + B)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
        cost A = cost B := by
  let e : Fin n ≃ Fin s ⊕ Fin (n-s) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hs])
  let D := fromBlocks B 0 0 (0 : Matrix (Fin (n-s)) (Fin (n-s)) ℤ)
  refine ⟨D.submatrix e e, ?_, ?_⟩
  · rw [← shifted_submatrix, smithCount_submatrix_equiv]
    unfold D
    rw [shifted_blocks, smithCount_fromBlocks]
    exact h.trans (Nat.le_add_right _ _)
  · rw [cost_equiv, show D = _ from rfl, cost_sum]
    simp [cost]

end ATG

