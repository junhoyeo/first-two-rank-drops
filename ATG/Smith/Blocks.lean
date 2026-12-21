module

public import ATG.Smith.Basic
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! The binary solution functor takes direct sums to products. -/

namespace ATG

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem smithSpace_fromBlocks (p : ℕ) (C : Matrix ι ι ℤ) (D : Matrix κ κ ℤ)
    (v : ι ⊕ κ → ZMod 2) :
    v ∈ smithSpace p (fromBlocks C 0 0 D) ↔
      v ∘ Sum.inl ∈ smithSpace p C ∧ v ∘ Sum.inr ∈ smithSpace p D := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at hx
    exact ⟨⟨x ∘ Sum.inl, fun i => hx (.inl i), rfl⟩,
      ⟨x ∘ Sum.inr, fun j => hx (.inr j), rfl⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
      rintro (i | j)
      · exact hx i
      · exact hy j
    · funext a
      cases a with
      | inl i => exact congrFun ex i
      | inr j => exact congrFun ey j

/-- Even unrestricted corrections cannot couple the capacities of distinct blocks. -/
theorem smithCount_fromBlocks (p : ℕ) (C : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    smithCount p (fromBlocks C 0 0 D) = smithCount p C + smithCount p D := by
  let W := smithSpace p (fromBlocks C 0 0 D)
  let V := smithSpace p C
  let U := smithSpace p D
  let f : W ≃ₗ[ZMod 2] (V × U) := {
    toFun := fun v =>
      ⟨⟨v.val ∘ Sum.inl, ((smithSpace_fromBlocks p C D _).mp v.property).1⟩,
       ⟨v.val ∘ Sum.inr, ((smithSpace_fromBlocks p C D _).mp v.property).2⟩⟩
    invFun := fun uv => ⟨Sum.elim uv.1.val uv.2.val,
      (smithSpace_fromBlocks p C D _).mpr ⟨uv.1.property,uv.2.property⟩⟩
    left_inv := by
      intro v
      apply Subtype.ext
      funext a
      cases a <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact f.finrank_eq.trans (Module.finrank_prod ..)

end ATG
