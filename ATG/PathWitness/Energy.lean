module

public import ATG.Paths.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Signed paths: existence and energy

Indexing the support by the path number and the edge number counts each
nonzero entry exactly once.
-/

namespace ATG

variable {n k t : ℕ}

/-- The available coordinates suffice for a collection of disjoint paths. -/
theorem signedPaths_exists (hn : k * (t+1) ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A k t := by
  classical
  obtain ⟨f⟩ : Nonempty ((Fin k × Fin (t+1)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let edge := fun i l => ∃ (r : Fin k) (j : Fin t),
    f (r, j.castSucc) = i ∧ f (r, j.succ) = l
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i l => if edge i l then 1 else 0
  refine ⟨A, f, ?_, ?_⟩
  · intro r j
    have h : edge (f (r, j.castSucc)) (f (r, j.succ)) := ⟨r, j, rfl, rfl⟩
    simp [A, h]
  · intro i l h
    by_contra hn'
    exact h (by simp [A, show ¬edge i l from hn'])

/-- A family of `k` disjoint signed paths of length `t` has energy `k*t`. -/
theorem SignedPaths.energy {A : Matrix (Fin n) (Fin n) ℤ} (h : SignedPaths A k t) :
    (∑ i, ∑ j, (A i j)^2) = (k : ℤ) * t := by
  obtain ⟨f, hs, he⟩ := h
  let edge : (Fin k × Fin t) → (Fin n × Fin n) :=
    fun p => (f (p.1, p.2.castSucc), f (p.1, p.2.succ))
  have hi : Function.Injective edge := by
    intro x y hxy
    have hx := f.injective (congrArg Prod.fst hxy :
      f (x.1, x.2.castSucc) = f (y.1, y.2.castSucc))
    exact Prod.ext (Prod.mk.inj hx).1 (Fin.castSucc_inj.mp (Prod.mk.inj hx).2)
  have hz (x : Fin n × Fin n) (hx : x ∉ Set.range edge) : (A x.1 x.2)^2 = 0 := by
    have hh : A x.1 x.2 = 0 := by
      by_contra hh'
      obtain ⟨r, j, hu, hv⟩ := he x.1 x.2 hh'
      exact hx ⟨(r, j), Prod.ext hu hv⟩
    simp [hh]
  have ht := Fintype.sum_of_injective edge hi (fun _ => (1 : ℤ))
    (fun x => (A x.1 x.2)^2) hz (fun x => (hs x.1 x.2).symm)
  simpa [Fintype.sum_prod_type] using ht.symm

end ATG
