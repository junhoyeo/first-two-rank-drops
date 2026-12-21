module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
The binary space of reductions of integral solutions modulo a power of two.
Its dimension is the number of free coordinates detected at that modulus.
-/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι]

/-- Reductions modulo two of integral vectors annihilated modulo `2 ^ p`. -/
def smithSpace (p : ℕ) (C : Matrix ι ι ℤ) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | ∃ x : ι → ℤ, (∀ i, (2 : ℤ)^p ∣ (C *ᵥ x) i) ∧
    (fun i => (x i : ZMod 2)) = v}
  zero_mem' := ⟨0, by simp, by funext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x + y, fun i => ?_, ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact dvd_add (hx i) (hy i)
    · ext i
      simp
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    refine ⟨(c.val : ℤ) • x, fun i => ?_, ?_⟩
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right (hx i) _
    · funext i
      simp [smul_eq_mul]

theorem mem_smithSpace (p : ℕ) (C : Matrix ι ι ℤ) (v : ι → ZMod 2) :
    v ∈ smithSpace p C ↔ ∃ x : ι → ℤ, (∀ i, (2 : ℤ)^p ∣ (C *ᵥ x) i) ∧
      (fun i => (x i : ZMod 2)) = v := Iff.rfl

/-- Dimension of the binary space of solutions which lift to modulus `2 ^ p`. -/
noncomputable def smithCount (p : ℕ) (C : Matrix ι ι ℤ) : ℕ :=
  Module.finrank (ZMod 2) (smithSpace p C)

theorem smithCount_le_card (p : ℕ) (C : Matrix ι ι ℤ) :
    smithCount p C ≤ Fintype.card ι := by
  simpa [smithCount, Module.finrank_fintype_fun_eq_card] using (smithSpace p C).finrank_le

theorem smithCount_iff_frame (p : ℕ) (C : Matrix ι ι ℤ) (k : ℕ) :
    k ≤ smithCount p C ↔
      ∃ x : Fin k → ι → ℤ, (∀ a i, (2 : ℤ)^p ∣ (C *ᵥ x a) i) ∧
        LinearIndependent (ZMod 2) (fun a i => (x a i : ZMod 2)) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
      (show k ≤ Module.finrank (ZMod 2) (smithSpace p C) from h)
    choose x hx he using fun a => (mem_smithSpace p C _).mp (v a).property
    refine ⟨x, hx, ?_⟩
    have heq : (fun a i => (x a i : ZMod 2)) = (smithSpace p C).subtype ∘ v := funext he
    rw [heq]
    exact hv.map' _ (Submodule.ker_subtype _)
  · rintro ⟨x,hx,hi⟩
    let v : Fin k → smithSpace p C := fun a =>
      ⟨fun i => (x a i : ZMod 2), x a, hx a, rfl⟩
    have hv : LinearIndependent (ZMod 2) v :=
      LinearIndependent.of_comp (smithSpace p C).subtype hi
    simpa [smithCount] using hv.fintype_card_le_finrank

end ATG
