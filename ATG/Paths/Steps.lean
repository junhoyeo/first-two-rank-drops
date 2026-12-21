module

public import ATG.Paths.Frame

@[expose] public section

/-!
# Following signed edges

At distance l along a path starting at a detecting coordinate, every lifted
witness is divisible by 2^(b*l); exactly the witness of that coordinate
fails to be divisible by the next power of two. This identifies both the
path and the position without choosing an ordering of the ambient vertices.
-/

namespace ATG.Paths
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unit_row {a : ι → ℤ} (h : (∑ i, (a i)^2) ≤ 1) (j : ι) (hj : a j ≠ 0) :
    (a j)^2 = 1 ∧ ∀ i, a i ≠ 0 → i = j := by
  rw [← add_sum_erase _ _ (mem_univ j)] at h
  have hp := sq_pos_of_ne_zero hj
  have hn : 0 ≤ ∑ i ∈ univ.erase j, (a i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∑ i ∈ univ.erase j, (a i)^2 = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro i hi
  by_contra hij
  exact hi ((sum_sq_eq_zero_iff _ a).mp hz i (mem_erase.mpr ⟨hij, mem_univ _⟩))

theorem lift_step {b q l : ℕ} {x y a : ℤ}
    (h : (2:ℤ)^(b+q) ∣ 2^b * x + a * y) (ha : a^2 = 1)
    (hl : b * (l+1) < b + q) (u : ℕ) (hu : u ≤ 1) :
    (2:ℤ)^(b * (l+1) + u) ∣ y ↔ (2:ℤ)^(b * l + u) ∣ x := by
  have hd : (2:ℤ)^(b*(l+1)+u) ∣ 2^b * x + a * y :=
    (pow_dvd_pow _ (by omega : b*(l+1)+u ≤ b+q)).trans h
  have h₁ : (2:ℤ)^(b*(l+1)+u) ∣ y ↔ (2:ℤ)^(b*(l+1)+u) ∣ a*y := by
    refine ⟨fun h => dvd_mul_of_dvd_right h _, fun h => ?_⟩
    have hh := dvd_mul_of_dvd_right h a
    rwa [← mul_assoc, ← sq, ha, one_mul] at hh
  have h₂ : (2:ℤ)^(b*(l+1)+u) ∣ a*y ↔ (2:ℤ)^(b*(l+1)+u) ∣ 2^b*x :=
    ⟨fun h => (dvd_add_left h).mp hd, fun h => (dvd_add_right h).mp hd⟩
  rw [h₁, h₂, show b*(l+1)+u = b+(b*l+u) by rw [Nat.mul_succ]; omega, pow_add]
  exact mul_dvd_mul_iff_left (by positivity)

omit [DecidableEq ι] in
theorem step_exists {b q l : ℕ} {x : ℤ} {a y : ι → ℤ}
    (h : (2:ℤ)^(b+q) ∣ 2^b * x + ∑ j, a j * y j)
    (hl : b * (l+1) < b + q) (hx : ¬ (2:ℤ)^(b*l+1) ∣ x) : ∃ j, a j ≠ 0 := by
  by_contra! hz
  simp [hz] at h
  have hd : (2:ℤ)^(b+(b*l+1)) ∣ 2^b * x :=
    (pow_dvd_pow _ (by rw [Nat.mul_succ] at hl; omega : b+(b*l+1) ≤ b+q)).trans h
  rw [pow_add] at hd
  exact hx ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)).mp hd)

theorem path_embedding (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q) (A : Matrix ι ι ℤ)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A))
    (hrow : ∀ i, (∑ j, (A i j)^2) ≤ 1) :
    ∃ f : (Fin k × Fin (t+1)) ↪ ι,
      ∀ (r : Fin k) (j : Fin t), (A (f (r, j.castSucc)) (f (r, j.succ)))^2 = 1 := by
  classical
  obtain ⟨g, v, hv, hstart⟩ := frame b q k A hr
  have hex (i : ι) : ∃ j : ι, (∃ l, A i l ≠ 0) → A i j ≠ 0 := by
    by_cases h : ∃ l, A i l ≠ 0
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨i, fun hh => (h hh).elim⟩
  choose next' hnext using hex
  let f := fun r l => next'^[l] (g r)
  have heq (r : Fin k) (l : ℕ) : f r (l+1) = next' (f r l) :=
    Function.iterate_succ_apply' _ _ _
  have active (r : Fin k) (l : ℕ) (hl : l < t)
      (h : ¬ (2:ℤ)^(b*l+1) ∣ v r (f r l)) : A (f r l) (f r (l+1)) ≠ 0 := by
    rw [heq]
    exact hnext _ (step_exists (hv r (f r l)) ((Nat.mul_le_mul_left b hl).trans_lt ht) h)
  have hval (l : ℕ) (hl : l ≤ t) (r s : Fin k) :
      (2:ℤ)^(b*l) ∣ v r (f s l) ∧ ((2:ℤ)^(b*l+1) ∣ v r (f s l) ↔ r ≠ s) := by
    induction l generalizing r s with
    | zero => simpa [f] using hstart r s
    | succ l ih =>
      have hl' : l ≤ t := by omega
      have hne := active s l hl (fun h => (ih hl' s s).2.mp h rfl)
      obtain ⟨ha, hau⟩ := unit_row (hrow _) _ hne
      have h := hv r (f s l)
      rw [Finset.sum_eq_single (f s (l+1)) (fun i _ hi =>
        mul_eq_zero.mpr (.inl (by by_contra h; exact hi (hau i h)))) (by simp)] at h
      have hp := lift_step h ha ((Nat.mul_le_mul_left b hl).trans_lt ht)
      have hd := (hp 0 (by decide)).mpr (ih hl' r s).1
      exact ⟨hd, (hp 1 (by decide)).trans (ih hl' r s).2⟩
  have hne (r : Fin k) (l : ℕ) (hl : l ≤ t) :
      ¬ (2:ℤ)^(b*l+1) ∣ v r (f r l) := fun h => (hval l hl r r).2.mp h rfl
  have hlt (r s : Fin k) (l j : Fin (t+1)) (h : f r l = f s j) : ¬ l.val < j.val := by
    intro hlt
    apply hne r l (by omega)
    rw [h]
    exact (pow_dvd_pow _ (Nat.mul_lt_mul_of_pos_left hlt hb :
      b*l.val+1 ≤ b*j.val)).trans (hval _ (by omega : j.val ≤ t) r s).1
  let F := fun p : Fin k × Fin (t+1) => f p.1 p.2
  have hi : Function.Injective F := by
    rintro ⟨r,l⟩ ⟨s,j⟩ (h : f r l = f s j)
    have he : l = j := Fin.ext (le_antisymm (le_of_not_gt (hlt s r j l h.symm))
      (le_of_not_gt (hlt r s l j h)))
    subst j
    have hrs : r = s := by
      by_contra hn
      apply hne r l (by omega)
      rw [h]
      exact (hval _ (by omega : l.val ≤ t) r s).2.mpr hn
    rw [hrs]
  refine ⟨⟨F, hi⟩, ?_⟩
  intro r l
  exact (unit_row (hrow _) _ (active r l l.isLt (hne r l (by omega)))).1

end ATG.Paths
