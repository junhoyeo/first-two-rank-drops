module

public import ATG.Smith.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Coordinates that separate a lifted binary kernel

Choose a minimal set of coordinates detecting the kernel modulo two.
Minimality supplies a separate witness for each of these coordinates.
-/

namespace ATG.Paths
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frame (b q k : ℕ) (A : Matrix ι ι ℤ)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)) :
    ∃ f : Fin k ↪ ι, ∃ v : Fin k → ι → ℤ,
      (∀ r i, (2 : ℤ)^(b+q) ∣ 2^b * v r i + ∑ j, A i j * v r j) ∧
      (∀ r s, (2 : ℤ) ∣ v r (f s) ↔ r ≠ s) := by
  classical
  let C := (2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A
  let V := smithSpace (b+q) C
  let detects := fun s : Finset ι => ∀ v : V, (∀ i ∈ s, v.val i = 0) → v = 0
  let good := univ.filter detects
  have hg : good.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro v hv
    exact Subtype.ext (funext fun i => hv i (mem_univ _))
  obtain ⟨s, hs, hmin⟩ := good.exists_min_image Finset.card hg
  have hdet : detects s := (mem_filter.mp hs).2
  let F : V →ₗ[ZMod 2] (s → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : s => i.val)).comp V.subtype
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact hdet v fun i hi => congrFun hv ⟨i, hi⟩
  have hk : k ≤ Fintype.card s := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at h
    exact hr.trans h
  obtain ⟨g⟩ : Nonempty (Fin k ↪ s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let f : Fin k ↪ ι := g.trans (Function.Embedding.subtype _)
  have hex (r : Fin k) : ∃ x : ι → ℤ,
      (∀ i, (2 : ℤ)^(b+q) ∣ 2^b * x i + ∑ j, A i j * x j) ∧
      (∀ a, (2 : ℤ) ∣ x (f a) ↔ r ≠ a) := by
    have hfr : f r ∈ s := (g r).property
    have he : ¬ detects (s.erase (f r)) := fun h =>
      (card_erase_lt_of_mem hfr).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    unfold detects at he
    push Not at he
    obtain ⟨v, hv, hn⟩ := he
    obtain ⟨x, hx, hxv⟩ := (mem_smithSpace (b+q) C _).mp v.property
    refine ⟨x, ?_, ?_⟩
    · intro i
      have hi := hx i
      unfold C at hi
      rw [add_mulVec, Matrix.smul_mulVec, one_mulVec] at hi
      exact hi
    · intro a
      have hcast : (2 : ℤ) ∣ x (f a) ↔ v.val (f a) = 0 := by
        rw [← hxv]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x (f a)) 2).symm
      rw [hcast]
      constructor
      · intro ha hra
        subst a
        apply hn
        apply hdet
        intro i hi
        by_cases h : i = f r
        · exact h.symm ▸ ha
        exact hv _ (mem_erase.mpr ⟨h, hi⟩)
      · exact fun h => hv _ (mem_erase.mpr ⟨fun he => h (f.injective he.symm), (g a).property⟩)
  choose v hv hv' using hex
  exact ⟨f, v, hv, hv'⟩

end ATG.Paths
