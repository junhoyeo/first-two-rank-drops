module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact row costs by a finite recurrence

A state records the weighted sum of the already processed rows of X.
The value at an unreachable state is infinity. The interval bound on the
coefficients is free at the requested targets: a diagonal deletion works.
-/

namespace ATG.Frames
open Finset

variable {V : Type*} [AddCommGroup V] [DecidableEq V] {n : ℕ}

def choices (d : ℕ) := Finset.Icc (-(d:ℤ)) (d:ℤ)

theorem choices_nonempty (d : ℕ) : (choices d).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Append one coefficient to the shortest representation of the preceding
residue. The ordering here is the order of the Fin indices. -/
noncomputable def dp (d : ℕ) : {n : ℕ} → (Fin n → V) → V → WithTop ℕ
  | 0, _, y => if y = 0 then 0 else ⊤
  | n+1, X, y => (choices d).inf' (choices_nonempty d) fun a =>
      dp d (fun j : Fin n => X j.castSucc) (y - a • X (Fin.last n)) +
        (↑(a.natAbs^2 : ℕ) : WithTop ℕ)

theorem dp_le (d : ℕ) (X : Fin n → V) (a : Fin n → ℤ)
    (ha : ∀ i, a i ∈ choices d) :
    dp d X (∑ i, a i • X i) ≤ (↑(∑ i, (a i).natAbs^2 : ℕ) : WithTop ℕ) := by
  induction n with
  | zero => simp [dp]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => (a i).natAbs^2),
      dp, Finset.inf'_le_iff]
    refine ⟨a (Fin.last n), ha _, ?_⟩
    rw [add_sub_cancel_right, Nat.cast_add]
    exact add_le_add (ih (fun j => X j.castSucc) (fun j => a j.castSucc)
      (fun i => ha _)) le_rfl

theorem dp_attained (d : ℕ) (X : Fin n → V) (y : V) (hy : dp d X y ≠ ⊤) :
    ∃ a : Fin n → ℤ, (∀ i, a i ∈ choices d) ∧ (∑ i, a i • X i) = y ∧
      dp d X y = (↑(∑ i, (a i).natAbs^2 : ℕ) : WithTop ℕ) := by
  induction n generalizing y with
  | zero =>
    have he : y = 0 := by simpa [dp] using hy
    subst y
    exact ⟨0,fun i => Fin.elim0 i, by simp, by simp [dp]⟩
  | succ n ih =>
    let X' := fun i : Fin n => X i.castSucc
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' (choices_nonempty d) (fun a =>
      dp d X' (y - a • X (Fin.last n)) + (↑(a.natAbs^2 : ℕ) : WithTop ℕ))
    rw [dp, he] at hy ⊢
    have hy' : dp d X' (y - a • X (Fin.last n)) ≠ ⊤ := by
      intro h
      exact hy (by rw [h, WithTop.top_add])
    obtain ⟨v,hv,hs,hc⟩ := ih X' _ hy'
    let u : Fin (n+1) → ℤ := Fin.snoc v a
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [u] using ha
      | cast j => simpa [u] using hv j
    · rw [Fin.sum_univ_castSucc]
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
      exact eq_sub_iff_add_eq.mp hs
    · rw [Fin.sum_univ_castSucc]
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last, hc, Nat.cast_add]

/-- Deleting one diagonal entry makes every requested state reachable. -/
theorem dp_cap (d : ℕ) (X : Fin n → V) (i : Fin n) :
    dp d X ((-(d:ℤ)) • X i) ≤ (↑(d^2 : ℕ) : WithTop ℕ) := by
  let a := fun j : Fin n => if i = j then -(d:ℤ) else 0
  have ha (j) : a j ∈ choices d := by
    apply Finset.mem_Icc.mpr
    unfold a
    split <;> omega
  have he : ∑ j, (a j).natAbs^2 = d^2 := by
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ h
      simp [a,Ne.symm h]
    · simp
  have h := dp_le d X a ha
  rw [he] at h
  simpa [a, ite_smul] using h

noncomputable def rowCost (d : ℕ) (X : Fin n → V) (i : Fin n) : ℕ :=
  (dp d X ((-(d:ℤ)) • X i)).untopD 0

theorem rowCost_eq (d : ℕ) (X : Fin n → V) (i : Fin n) :
    (rowCost d X i : WithTop ℕ) = dp d X ((-(d:ℤ)) • X i) := by
  have hf := (dp_cap d X i).trans_lt (WithTop.coe_lt_top _)
  obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp hf.ne
  unfold rowCost
  rw [← hm]
  rfl

theorem rowCost_attained (d : ℕ) (X : Fin n → V) (i : Fin n) :
    ∃ a : Fin n → ℤ, (∑ j, a j • X j) = (-(d:ℤ)) • X i ∧
      (∑ j, (a j).natAbs^2) = rowCost d X i := by
  obtain ⟨a,_,hs,hc⟩ := dp_attained d X _ ((dp_cap d X i).trans_lt (WithTop.coe_lt_top _)).ne
  exact ⟨a, hs, WithTop.coe_injective (hc.symm.trans (rowCost_eq d X i).symm)⟩

theorem rowCost_le (d : ℕ) (X : Fin n → V) (i : Fin n) (a : Fin n → ℤ)
    (ha : (∑ j, a j • X j) = (-(d:ℤ)) • X i) :
    rowCost d X i ≤ ∑ j, (a j).natAbs^2 := by
  apply (Nat.cast_le (α := WithTop ℕ)).mp
  rw [rowCost_eq]
  by_cases h : d^2 ≤ ∑ j, (a j).natAbs^2
  · exact (dp_cap d X i).trans (WithTop.coe_le_coe.mpr h)
  rw [← ha]
  apply dp_le
  intro j
  have hle : (a j).natAbs^2 ≤ ∑ l, (a l).natAbs^2 :=
    Finset.single_le_sum (f := fun l => (a l).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hlt := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le d) (hle.trans_lt (not_le.mp h))
  exact Finset.mem_Icc.mpr (by omega)

end ATG.Frames

