module

public import ATG.Paths.Budget
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# No branching at one or two levels

The hypotheses here only concern the rank of the lift and the total cost.
No nonsingularity hypothesis on the decoded matrix is needed.
-/

namespace ATG.Paths

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k b q : ℕ}

omit [DecidableEq ι] in
private theorem div_zero_row {A : Matrix ι ι ℤ} {x : ι → ℤ} {i : ι}
    (h : (2:ℤ)^(b+q) ∣ 2^b * x i + ∑ j, A i j * x j)
    (hi : (∑ j, (A i j)^2) = 0) : (2:ℤ)^q ∣ x i := by
  have hz : (∑ j, A i j * x j) = 0 := sum_eq_zero fun j hj => by
    rw [(sum_sq_eq_zero_iff _ (A i)).mp hi j hj, zero_mul]
  rw [hz, add_zero, pow_add] at h
  exact (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)).mp h

omit [DecidableEq ι] in
private theorem active_cost {A : Matrix ι ι ℤ} {x : ι → ℤ} {i : ι}
    (h : (2:ℤ)^(b+q) ∣ 2^b * x i + ∑ j, A i j * x j)
    (hq : 0 < q) (hx : ¬ (2 : ℤ) ∣ x i) :
    1 ≤ ∑ j, (A i j)^2 := by
  have hp : 0 ≤ ∑ j, (A i j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hlt
  exact hx ((dvd_pow_self (2:ℤ) hq.ne').trans (div_zero_row h (by omega)))

/-- The selected coordinates cost one each, so at total cost k no row can branch. -/
theorem one_level_rows (A : Matrix ι ι ℤ) (hq : 0 < q)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A))
    (he : (∑ i, ∑ j, (A i j)^2) = (k:ℤ)) :
    ∀ i, (∑ j, (A i j)^2) ≤ 1 := by
  obtain ⟨f, v, hv, hs⟩ := frame b q k A hr
  exact first_budget _ f (fun i => sum_nonneg fun _ _ => sq_nonneg _)
    (fun r => active_cost (hv r (f r)) hq (fun h => (hs r r).mp h rfl)) he

/-- If x has just one odd coordinate, then every entry of the corresponding
column is zero in a matrix of row cost at most two annihilating x modulo two. -/
private theorem zero_column {A : Matrix ι ι ℤ} {x : ι → ℤ} {i c : ι}
    (hb : 0 < b) (hc : ¬ (2:ℤ) ∣ x c) (hrest : ∀ j, j ≠ c → (2:ℤ) ∣ x j)
    (h : (2:ℤ)^(b+q) ∣ 2^b * x i + ∑ j, A i j * x j)
    (hrow : (∑ j, (A i j)^2) ≤ 2) : A i c = 0 := by
  have hsum : (2:ℤ) ∣ ∑ j, A i j * x j :=
    (dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) hb.ne') _)).mp
      ((dvd_pow_self (2:ℤ) (by omega : b+q ≠ 0)).trans h)
  rw [← add_sum_erase _ _ (mem_univ c)] at hsum
  have hdiv : (2:ℤ) ∣ A i c * x c := (dvd_add_left (Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_right (hrest j (mem_erase.mp hj).1) _)).mp hsum
  have hd : (2:ℤ) ∣ A i c :=
    even_iff_two_dvd.mp ((Int.even_mul.mp (even_iff_two_dvd.mpr hdiv)).resolve_right
      (fun h => hc (even_iff_two_dvd.mp h)))
  have hle := (single_le_sum (f := fun j => (A i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ c)).trans hrow
  have h₁ : -1 ≤ A i c := by nlinarith [sq_nonneg (A i c + 2)]
  have h₂ : A i c ≤ 1 := by nlinarith [sq_nonneg (A i c - 2)]
  omega

/-- At total cost 2k, every selected source of cost one forces a separate
target. A selected source of cost two would have no possible target carrying
its own lifted witness. -/
theorem two_level_rows (A : Matrix ι ι ℤ) (hb : 0 < b) (hq : b < q)
    (hr : k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A))
    (he : (∑ i, ∑ j, (A i j)^2) = (k:ℤ)*2) :
    ∀ i, (∑ j, (A i j)^2) ≤ 1 := by
  classical
  obtain ⟨f, v, hv, hs⟩ := frame b q k A hr
  let m := fun i => ∑ j, (A i j)^2
  have hpos (r : Fin k) : 1 ≤ m (f r) :=
    active_cost (hv r (f r)) (by omega) (fun h => (hs r r).mp h rfl)
  let S := {r : Fin k // m (f r) = 1}
  have hex (s : S) : ∃ j, A (f s.val) j ≠ 0 := by
    by_contra! hn
    have hm : m (f s.val) = 0 := by simp [m, hn]
    exact zero_ne_one (hm.symm.trans s.property)
  choose g hg using hex
  have hstep (r : Fin k) (s : S) : (2:ℤ) ∣ v r (g s) ∧
      ((2:ℤ)^(b+1) ∣ v r (g s) ↔ r ≠ s.val) := by
    obtain ⟨ha, huniq⟩ := unit_row (show (∑ j, (A (f s.val) j)^2) ≤ 1 from s.property.le)
      _ (hg s)
    have h := hv r (f s.val)
    rw [Finset.sum_eq_single (g s) (fun i _ hi =>
      mul_eq_zero.mpr (.inl (by by_contra h; exact hi (huniq i h)))) (by simp)] at h
    have hp := lift_step (l := 0) h ha (by simp; omega)
    constructor
    · have hd : (2:ℤ)^b ∣ v r (g s) := by simpa using (hp 0 (by decide))
      exact (dvd_pow_self (2:ℤ) hb.ne').trans hd
    · simpa using (hp 1 (by decide)).trans (by simpa using hs r s.val :
        (2:ℤ)^(b*0+1) ∣ v r (f s.val) ↔ r ≠ s.val)
  have hg_inj : Function.Injective g := by
    intro s u h
    apply Subtype.ext
    by_contra hne
    have hh := (hstep s.val u).2.mpr hne
    rw [← h] at hh
    exact (hstep s.val s).2.mp hh rfl
  have hdisj (r : Fin k) (s : S) : f r ≠ g s := by
    intro h
    apply (hs r r).mp _ rfl
    rw [h]
    exact (hstep r s).1
  have hgcost (s : S) : 1 ≤ m (g s) := by
    have hp : 0 ≤ m (g s) := sum_nonneg fun _ _ => sq_nonneg _
    by_contra! hlt
    have hz := div_zero_row (hv s.val (g s)) (by change m (g s) = 0; omega)
    exact (hstep s.val s).2.mp ((pow_dvd_pow _ (by omega : b+1 ≤ q)).trans hz) rfl
  obtain ⟨hrow, hclass, htwo⟩ := second_budget m f ⟨g, hg_inj⟩
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hpos hgcost hdisj he
  have hodd (r : Fin k) : ¬ (2:ℤ) ∣ v r (f r) := fun h => (hs r r).mp h rfl
  have hrest (r : Fin k) (j : ι) (hj : j ≠ f r) : (2:ℤ) ∣ v r j := by
    by_cases hz : m j = 0
    · exact (dvd_pow_self _ (by omega : q ≠ 0)).trans (div_zero_row (hv r j) hz)
    rcases hclass j hz with ⟨u, rfl⟩ | ⟨s, rfl⟩
    · exact (hs r u).mpr (fun h => hj (congrArg f h.symm))
    · exact (hstep r s).1
  intro i
  change m i ≤ 1
  by_contra! hgt
  obtain ⟨r, rfl⟩ := htwo i (by have := hrow i; omega)
  have hd : (2:ℤ)^(b+1) ∣ ∑ j, A (f r) j * v r j := by
    apply Finset.dvd_sum
    intro j _
    by_cases hz : m j = 0
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : b+1 ≤ q)).trans
        (div_zero_row (hv r j) hz)) _
    rcases hclass j hz with ⟨u, rfl⟩ | ⟨s, rfl⟩
    · rw [zero_column hb (hodd u) (hrest u) (hv u (f r)) (hrow _), zero_mul]
      exact dvd_zero _
    · apply dvd_mul_of_dvd_right
      apply (hstep r s).2.mpr
      intro heq
      rw [heq, s.property] at hgt
      omega
  have hmul := (dvd_add_left hd).mp ((pow_dvd_pow _ (by omega : b+1 ≤ b+q)).trans
    (hv r (f r)))
  rw [pow_succ] at hmul
  exact hodd r ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)).mp hmul)

end ATG.Paths
