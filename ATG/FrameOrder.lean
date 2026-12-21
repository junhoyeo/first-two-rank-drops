module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-! Reordering a frame and choosing one ordering of each multiset. -/

namespace ATG

/-- Place the specified ordered coordinates first, then enumerate their complement. -/
theorem frame_reorder {n k : ℕ} (_hk : k ≤ n) (f : Fin k ↪ Fin n) :
    ∃ e : Fin k ⊕ Fin (n-k) ≃ Fin n, ∀ i, e (.inl i) = f i := by
  classical
  have hc : Fintype.card (↥(Set.range f)ᶜ : Type) = n-k := by
    rw [Fintype.card_compl_set, Fintype.card_range f, Fintype.card_fin, Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective f f.injective) g).trans
    (Equiv.Set.sumCompl (Set.range f)), fun _ => rfl⟩

/-- Choose one enumerating tuple for every multiset. Equal counts give
equivalences on each fiber, hence a permutation of all indices. -/
theorem frame_multiset {m : ℕ} {V : Type} :
    ∃ repr : Sym V m → Fin m → V, ∀ y : Fin m → V,
      ∃ z : Sym V m, ∃ e : Equiv.Perm (Fin m), ∀ i, repr z i = y (e i) := by
  classical
  have rep (z : Sym V m) : ∃ x : Fin m → V, Finset.univ.val.map x = z.val := by
    have h : (z.val.toList).length = m := (Multiset.length_toList _).trans z.property
    suffices ∀ l : List V, l.length = m → (l : Multiset V) = z.val →
        ∃ x : Fin m → V, Finset.univ.val.map x = z.val from
      this z.val.toList h (Multiset.coe_toList _)
    intro l hl he
    subst m
    refine ⟨l.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get, he]
  choose repr hr using rep
  refine ⟨repr, fun y => ?_⟩
  let z : Sym V m := Sym.mk (Finset.univ.val.map y) (by simp)
  have he : Finset.univ.val.map (repr z) = Finset.univ.val.map y := hr z
  have hc (v : V) : Fintype.card {i // repr z i = v} = Fintype.card {i // y i = v} := by
    have h := congrArg (Multiset.count v) he
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm (a := v), Finset.card] using h
  let g := fun v => Fintype.equivOfCardEq (hc v)
  exact ⟨z, Equiv.ofFiberEquiv g, fun i => (Equiv.ofFiberEquiv_map g i).symm⟩

end ATG
