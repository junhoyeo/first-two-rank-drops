module

public import ATG.Frames.Normalize
public import ATG.Frames.Recurrence
public import ATG.GridCost

@[expose] public section

/-!
# The exact finite recurrence for arbitrary rank deficits

Fix k pivot coordinates. Enumerate one ordering of each multiset of
nonpivot residue rows, then take the sum of the n row optima at the
targets -d x_i. The proof identifies its minimum with an IsLeast in
the original real model, even for singular corrected matrices.
-/

namespace ATG
open Matrix Finset

namespace Frames

variable {n k p : ℕ}

/-- The free rows are a multiset, not an ordered tuple. -/
abbrev Tails (n p k : ℕ) := Sym (Vec p k) (n-k)

theorem tail_count (n p k : ℕ) :
    Fintype.card (Tails n p k) = ((2^p)^k + (n-k) - 1).choose (n-k) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_fin, ZMod.card]

noncomputable def orderRows (z : Tails n p k) : Fin (n-k) → Vec p k :=
  (frame_multiset (m:=n-k) (V:=Vec p k)).choose z

/-- Place the k pivots before the free rows. -/
noncomputable def indices (hk : k ≤ n) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hk])

noncomputable def frame (hk : k ≤ n) (z : Tails n p k) : Fin n → Vec p k :=
  (Sum.elim (fun i => (1 : Matrix (Fin k) (Fin k) (ZMod (2^p))) i)
    (orderRows (n:=n) z)) ∘ (indices hk).symm

theorem frame_pivot (hk : k ≤ n) (z : Tails n p k) (i : Fin k) :
    frame hk z (indices hk (.inl i)) = (1 : Matrix (Fin k) (Fin k) (ZMod (2^p))) i := by
  simp [frame]

/-- The sum of the exact recurrence values at the n targets. -/
noncomputable def score (b q : ℕ) (hk : k ≤ n) (z : Tails n (b+q) k) : ℕ :=
  ∑ i, rowCost (2^b) (frame hk z) i

/-- Every representation of the pivot rows is a relabeling of a frame
appearing in the multiset search. -/
theorem reorder (hk : k ≤ n) (X : Fin n → Vec p k) (f : Fin k ↪ Fin n)
    (hf : ∀ i, X (f i) = (1 : Matrix (Fin k) (Fin k) (ZMod (2^p))) i) :
    ∃ z : Tails n p k, ∃ e : Equiv.Perm (Fin n), ∀ i, frame hk z i = X (e i) := by
  obtain ⟨g,hg⟩ := frame_reorder hk f
  obtain ⟨z,σ,hz⟩ := (frame_multiset (m:=n-k) (V:=Vec p k)).choose_spec
    (fun j => X (g (.inr j)))
  let ρ := Equiv.sumCongr (Equiv.refl (Fin k)) σ
  let e := (indices hk).symm.trans (ρ.trans g)
  refine ⟨z,e,?_⟩
  intro i
  obtain ⟨i,rfl⟩ := (indices hk).surjective i
  cases i with
  | inl i => simp [frame_pivot, e, ρ, hg, hf]
  | inr i =>
    simp only [frame, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      e, Equiv.trans_apply, ρ, Equiv.sumCongr_apply, Sum.map_inr]
    exact hz i

theorem score_upper (b q : ℕ) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : k ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A)) :
    ∃ z : Tails n (b+q) k, score b q hk z ≤ Support.cost A := by
  obtain ⟨f,X,hf,hx⟩ := normalize b q A h
  obtain ⟨z,e,he⟩ := reorder hk X f hf
  refine ⟨z,?_⟩
  unfold Support.cost score
  rw [← Equiv.sum_comp e (fun i => ∑ j, (A i j).natAbs^2)]
  apply Finset.sum_le_sum
  intro i _
  rw [← Equiv.sum_comp e (fun j => (A (e i) j).natAbs^2)]
  apply rowCost_le (2^b) (frame hk z) i (fun j => A (e i) (e j))
  simp only [he]
  rw [Equiv.sum_comp e (fun j => A (e i) j • X j)]
  exact hx (e i)

theorem score_attained (b q : ℕ) (hk : k ≤ n) (hpos : 0 < b+q)
    (z : Tails n (b+q) k) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      k ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
      Support.cost A = score b q hk z := by
  choose rows hfit hcost using rowCost_attained (2^b) (frame hk z)
  refine ⟨Matrix.of rows, smith_of_fits b q hpos _ (fun i => indices hk (.inl i))
    (frame_pivot hk z) _ hfit, ?_⟩
  exact Finset.sum_congr rfl fun i _ => hcost i

end Frames

open Frames

/-- The recurrence computes the least rank-constrained error, with an
attained minimum on both the multiset side and the original matrix side. -/
theorem frame_minimum {n k : ℕ} (b q : ℕ) (hk : k ≤ n) (hpos : 0 < b+q) :
    ∃ m : ℕ, IsLeast (Set.range (score b q hk)) m ∧
      IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
        Grid ((2:ℤ)^b) Z ∧ Z.rank + k ≤ n ∧ error ((2:ℤ)^q) Z K = e}
        (Real.sqrt (m:ℝ) / (2:ℝ)^b) := by
  classical
  have hne : (Finset.univ : Finset (Tails n (b+q) k)).Nonempty :=
    ⟨Sym.replicate _ 0, Finset.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image _ (score b q hk) hne
  refine ⟨score b q hk z, ⟨⟨z,rfl⟩,?_⟩, (grid_cost_least _ _ _ _).mp
    ⟨score_attained b q hk hpos z,?_⟩⟩
  · rintro _ ⟨y,rfl⟩
    exact hz y (Finset.mem_univ _)
  · rintro _ ⟨A,hA,rfl⟩
    obtain ⟨y,hy⟩ := score_upper b q hk A hA
    exact (hz y (Finset.mem_univ _)).trans hy

end ATG

