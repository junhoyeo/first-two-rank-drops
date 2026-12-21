module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix Finset
namespace ATG.Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak connectivity, written in terms of two-colourings. -/
def Connected (A : Matrix ι ι ℤ) : Prop :=
  ∀ f : ι → ZMod 2, (∀ i j, A i j ≠ 0 → f i = f j) → ∀ i j, f i = f j

/-- Directed non-loop support, with one edge per nonzero entry. -/
abbrev Edge (A : Matrix ι ι ℤ) := {e : ι × ι // e.1 ≠ e.2 ∧ A e.1 e.2 ≠ 0}

def incidence (A : Matrix ι ι ℤ) : Matrix ι (Edge A) (ZMod 2) :=
  Matrix.of fun i e => (if i = e.val.1 then 1 else 0) - (if i = e.val.2 then 1 else 0)


lemma incidence_transpose (A : Matrix ι ι ℤ) (f : ι → ZMod 2) (e : Edge A) :
    ((incidence A)ᵀ *ᵥ f) e = f e.val.1 - f e.val.2 := by
  simp [Matrix.mulVec, dotProduct, incidence, sub_mul, ite_mul, sum_sub_distrib]

theorem rank_bound [Nonempty ι] {A : Matrix ι ι ℤ} (hc : Connected A) :
    Fintype.card ι ≤ (incidence A).rank + 1 := by
  let i := Classical.arbitrary ι
  let K := LinearMap.ker (incidence A)ᵀ.mulVecLin
  have constant (x : K) (j : ι) : x.val j = x.val i := by
    apply hc x.val _ j i
    intro u v huv
    by_cases he : u = v
    · rw [he]
    have h := congrFun (LinearMap.mem_ker.mp x.property) (⟨(u,v),he,huv⟩ : Edge A)
    rw [Matrix.mulVecLin_apply, incidence_transpose A x.val ⟨(u,v),he,huv⟩] at h
    exact sub_eq_zero.mp h
  let ev := (LinearMap.proj i : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp K.subtype
  have hin : Function.Injective ev := by
    intro x y he
    apply Subtype.ext
    funext j
    rw [constant x j, constant y j]
    exact he
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_self] at h
  have r := (incidence A)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at r
  change (incidence A)ᵀ.rank + Module.finrank (ZMod 2) K = _ at r
  rw [Matrix.rank_transpose] at r
  omega

theorem kernel_bound [Nonempty ι] {A : Matrix ι ι ℤ} (hc : Connected A) :
    Module.finrank (ZMod 2) (LinearMap.ker (incidence A).mulVecLin) +
      Fintype.card ι ≤ Fintype.card (Edge A) + 1 := by
  have h := rank_bound hc
  have r := (incidence A).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at r
  unfold Matrix.rank at h
  omega

def cost (A : Matrix ι ι ℤ) : ℕ := ∑ i, ∑ j, (A i j).natAbs ^ 2

def weight (A : Matrix ι ι ℤ) (i j : ι) : ℕ :=
  if i ≠ j ∧ A i j ≠ 0 then 1 else 0

lemma card_edge (A : Matrix ι ι ℤ) :
    Fintype.card (Edge A) = ∑ i, ∑ j, weight A i j := by
  unfold Edge weight
  rw [Fintype.card_subtype (fun e : ι × ι => e.1 ≠ e.2 ∧ A e.1 e.2 ≠ 0)]
  rw [← Fintype.sum_prod_type (fun e : ι × ι => if e.1 ≠ e.2 ∧ A e.1 e.2 ≠ 0 then (1:ℕ) else 0)]
  simp

omit [Fintype ι] in
lemma weight_le (A : Matrix ι ι ℤ) (i j : ι) :
    weight A i j ≤ (A i j).natAbs ^ 2 := by
  unfold weight
  split
  · rename_i h
    exact Nat.one_le_pow _ _ (Int.natAbs_pos.mpr h.2)
  · exact Nat.zero_le _

theorem edge_le_cost (A : Matrix ι ι ℤ) : Fintype.card (Edge A) ≤ cost A := by
  rw [card_edge]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => weight_le A i j

omit [DecidableEq ι] in
lemma cast_cost (A : Matrix ι ι ℤ) : (cost A : ℤ) = ∑ i, ∑ j, (A i j)^2 := by
  simp [cost, sq_abs]

end ATG.Support
