module

public import ATG.Paths.Unit

@[expose] public section

/-!
# Accounting for the first two steps

Each selected source costs at least one. Every source of cost one forces a
separate active target row. Equality accounts for every active coordinate.
-/

namespace ATG.Paths

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem first_budget (m : ι → ℤ) (f : Fin k ↪ ι)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ r, 1 ≤ m (f r)) (he : (∑ i, m i) = k) :
    ∀ i, m i ≤ 1 := by
  let w := fun i => if i ∈ univ.image f then (1:ℤ) else 0
  have hw (i : ι) (_ : i ∈ univ) : w i ≤ m i := by
    by_cases hi : i ∈ univ.image f
    · obtain ⟨r, _, hr⟩ := mem_image.mp hi
      simpa [w, hi, ← hr] using hs r
    · simpa only [w, hi, ite_false] using hm i
  have ht : ∑ i, w i = ∑ i, m i := by
    unfold w
    rw [he, sum_boole]
    simp [card_image_of_injective _ f.injective]
  intro i
  rw [← (sum_eq_sum_iff_of_le hw).mp ht i (mem_univ _)]
  unfold w
  split <;> omega

theorem second_budget (m : ι → ℤ) (f : Fin k ↪ ι)
    (g : {r : Fin k // m (f r) = 1} ↪ ι)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ r, 1 ≤ m (f r))
    (ht : ∀ r, 1 ≤ m (g r)) (hd : ∀ r s, f r ≠ g s)
    (he : (∑ i, m i) = (k:ℤ)*2) :
    (∀ i, m i ≤ 2) ∧ (∀ i, m i ≠ 0 → (∃ r, f r = i) ∨ (∃ s, g s = i)) ∧
    (∀ i, m i = 2 → ∃ r, f r = i) := by
  let s := univ.image f
  let t := univ.image g
  let light := fun i => m i = 1
  let w := fun i => (if i ∈ s then (if light i then (1:ℤ) else 2) else 0) +
                    (if i ∈ t then (1:ℤ) else 0)
  have disj (i : ι) (hi : i ∈ s) : i ∉ t := by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    intro hj
    obtain ⟨u, _, hu⟩ := mem_image.mp hj
    exact hd r u hu.symm
  have hw (i : ι) (_ : i ∈ univ) : w i ≤ m i := by
    by_cases hi : i ∈ s
    · have h := disj i hi
      obtain ⟨r, _, hr⟩ := mem_image.mp hi
      have hm' : 1 ≤ m i := hr ▸ hs r
      simp only [w, hi, h, light, ite_true, ite_false, add_zero]
      split <;> omega
    by_cases hj : i ∈ t
    · obtain ⟨u, _, hu⟩ := mem_image.mp hj
      have hm' : 1 ≤ m i := hu ▸ ht u
      simpa [w, hi, hj] using hm'
    · simpa [w, hi, hj] using hm i
  have hcost : (∑ i, w i) = ∑ i, m i := by
    unfold w
    rw [he, sum_add_distrib, sum_ite_mem, univ_inter, sum_boole]
    have hs' : (∑ i ∈ s, if light i then (1:ℤ) else 2) =
        (k:ℤ)*2 - ↑(Fintype.card {r : Fin k // m (f r) = 1}) := by
      unfold s
      rw [sum_image f.injective.injOn]
      have ident (r : Fin k) : (if light (f r) then (1:ℤ) else 2) =
          2 - (if m (f r) = 1 then 1 else 0) := by unfold light; split <;> omega
      simp only [ident, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_boole, Fintype.card_subtype]
    rw [hs']
    have ht' : univ.filter (fun x => x ∈ t) = t := by ext; simp
    rw [ht']
    unfold t
    rw [card_image_of_injective _ g.injective, card_univ, sub_add_cancel]
  have hi (i : ι) : m i = w i := ((sum_eq_sum_iff_of_le hw).mp hcost i (mem_univ _)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hi]
    by_cases h : i ∈ s
    · simp only [w, h, disj i h, ite_true, ite_false, add_zero]
      split <;> omega
    simp only [w, h, ite_false, zero_add]
    split <;> omega
  · intro i hn
    by_cases h : i ∈ s
    · left
      simpa [s] using h
    right
    have h' : i ∈ t := by
      by_contra ht'
      exact hn (by rw [hi]; simp [w, h, ht'])
    simpa [t] using h'
  · intro i h
    have h' : i ∈ s := by
      by_contra hs'
      rw [hi] at h
      simp only [w, hs', ite_false, zero_add] at h
      split at h <;> omega
    simpa [s] using h'

end ATG.Paths
