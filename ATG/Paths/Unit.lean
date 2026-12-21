module

public import ATG.Paths.Steps
public import ATG.Paths.Basic

@[expose] public section

/-!
# Rigidity for errors of row cost at most one

The paths found by following modular witnesses cost exactly kt steps.
Equality in the total energy leaves no additional entries.
-/

namespace ATG
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Paths.embedding_energy {k t : ℕ} (A : Matrix ι ι ℤ)
    (f : (Fin k × Fin (t+1)) ↪ ι)
    (hf : ∀ (r : Fin k) (j : Fin t), (A (f (r, j.castSucc)) (f (r, j.succ)))^2 = 1) :
    (k:ℤ)*t ≤ ∑ i, ∑ j, (A i j)^2 ∧
    ((∑ i, ∑ j, (A i j)^2) = (k:ℤ)*t →
      ∀ i l, A i l ≠ 0 → ∃ (r : Fin k) (j : Fin t),
        f (r, j.castSucc) = i ∧ f (r, j.succ) = l) := by
  let edge : Fin k × Fin t → ι × ι := fun p => (f (p.1, p.2.castSucc), f (p.1, p.2.succ))
  have hinj : Function.Injective edge := by
    intro x y h
    have hh := f.injective (congrArg Prod.fst h :
      f (x.1, x.2.castSucc) = f (y.1, y.2.castSucc))
    exact Prod.ext (Prod.mk.inj hh).1 (Fin.castSucc_inj.mp (Prod.mk.inj hh).2)
  let u := univ.image edge
  let w := fun p : ι × ι => (A p.1 p.2)^2
  have hu : ∑ p ∈ u, w p = (k:ℤ)*t := by
    unfold u
    rw [sum_image hinj.injOn]
    simp [w, edge, hf]
  have h := sum_sdiff (f := w) (subset_univ u)
  rw [hu, ← univ_product_univ, sum_product] at h
  change (∑ p ∈ univ \ u, w p) + (k:ℤ)*t = ∑ i, ∑ j, (A i j)^2 at h
  have hp (p) : 0 ≤ w p := sq_nonneg _
  have hpos : 0 ≤ ∑ p ∈ univ \ u, w p := sum_nonneg fun p _ => hp p
  refine ⟨by omega, ?_⟩
  intro he i l hil
  have hz : ∑ p ∈ univ \ u, w p = 0 := by omega
  have hmem : (i,l) ∈ u := by
    by_contra hn
    have hw := (sum_eq_zero_iff_of_nonneg (fun p _ => hp p)).mp hz (i,l)
      (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    exact (sq_pos_of_ne_zero hil).ne' hw
  obtain ⟨⟨r,j⟩, _, hr⟩ := mem_image.mp hmem
  exact ⟨r, j, (Prod.mk.inj hr).1, (Prod.mk.inj hr).2⟩

/-- The uncapped lower bound for arbitrary row-unit errors. -/
theorem unit_paths_bound (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q) (A : Matrix ι ι ℤ)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A))
    (hrow : ∀ i, (∑ j, (A i j)^2) ≤ 1) :
    (k:ℤ)*t ≤ ∑ i, ∑ j, (A i j)^2 := by
  obtain ⟨f, hf⟩ := Paths.path_embedding b q k t hb ht A hr hrow
  exact (Paths.embedding_energy A f hf).1

/-- Equality for arbitrary row-unit errors forces exactly k disjoint paths. -/
theorem unit_paths (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q) (A : Matrix ι ι ℤ)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A))
    (hrow : ∀ i, (∑ j, (A i j)^2) ≤ 1)
    (he : (∑ i, ∑ j, (A i j)^2) = (k:ℤ)*t) :
    ∃ f : (Fin k × Fin (t+1)) ↪ ι,
      (∀ (r : Fin k) (j : Fin t), (A (f (r, Fin.castSucc j)) (f (r, Fin.succ j)))^2 = 1) ∧
      (∀ i l, A i l ≠ 0 → ∃ (r : Fin k) (j : Fin t),
        f (r, Fin.castSucc j) = i ∧ f (r, Fin.succ j) = l) := by
  obtain ⟨f, hf⟩ := Paths.path_embedding b q k t hb ht A hr hrow
  exact ⟨f, hf, (Paths.embedding_energy A f hf).2 he⟩

end ATG
