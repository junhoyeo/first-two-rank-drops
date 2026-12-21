module

public import ATG.Paths.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closing a collection of paths

The kernel is built one path at a time. Along a signed edge of weight
`a`, the next coordinate is `-a*d` times the previous coordinate.
The terminal value is divisible by the wrap spacing, which permits a
single correction back to the start of that path.
-/

namespace ATG

open Matrix

variable {n k t : ℕ}

private theorem row_product (A : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin k) ℤ) (i l : Fin n) (s : Fin k)
    (h : ∀ j, A i j ≠ 0 → j = l) :
    (A * V) i s = A i l * V l s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  intro j _ hj
  rw [show A i j = 0 by exact of_not_not (fun hh => hj (h _ hh)), zero_mul]

private theorem path_rank (Z : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin k) ℤ) (start : Fin k → Fin n)
    (hk : Z * V = 0) (hs : ∀ r s, V (start r) s = if r = s then 1 else 0) :
    (Z.map (fun z => (z : ℝ))).rank + k ≤ n := by
  let W := V.map (Int.castRingHom ℝ)
  have hid : W.submatrix start id = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [W, Matrix.one_apply, hs, apply_ite]
  have hv := Matrix.rank_submatrix_le W start id
  rw [hid, Matrix.rank_one, Fintype.card_fin] at hv
  have hz : Z.map (Int.castRingHom ℝ) * W = 0 := by
    unfold W
    rw [← Matrix.map_mul, hk]
    ext i j
    simp
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Fintype.card_fin] at h
  exact (Nat.add_le_add_left hv _).trans h

/-- A signed path family admits an integral lift of rank at most `n-k`
whenever the spacing divides the terminal power. -/
theorem SignedPaths.lift {A : Matrix (Fin n) (Fin n) ℤ} (h : SignedPaths A k t)
    (d M : ℤ) (hM : M ∣ d^t) :
    ∃ K : Matrix (Fin n) (Fin n) ℤ, ((d • (1 : Matrix (Fin n) (Fin n) ℤ) +
      A + (d*M) • K).map (fun z => (z : ℝ))).rank + k ≤ n := by
  obtain ⟨f, hs, he⟩ := h
  let a (r : Fin k) (j : Fin t) := A (f (r, j.castSucc)) (f (r, j.succ))
  let v (r : Fin k) : Fin (t+1) → ℤ :=
    Fin.induction (motive := fun _ => ℤ) 1 (fun j u => -(a r j) * d * u)
  have v0 (r : Fin k) : v r 0 = 1 := rfl
  have vs (r : Fin k) (j : Fin t) :
      v r j.succ = -(a r j) * d * v r j.castSucc := rfl
  have hdiv (r : Fin k) (j : Fin (t+1)) : d^j.val ∣ v r j := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [vs, Fin.val_succ, pow_succ, mul_comm (d^j.val), mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left d ih) _
  have hend (r : Fin k) : M ∣ v r (Fin.last t) :=
    hM.trans (hdiv r (Fin.last t))
  choose u hu using hend
  let V : Matrix (Fin n) (Fin k) ℤ := Matrix.of <|
    Function.extend f (fun p s => v p.1 p.2 * (if p.1 = s then 1 else 0)) (fun _ _ => 0)
  have hv (r : Fin k) (j : Fin (t+1)) (s : Fin k) :
      V (f (r,j)) s = v r j * (if r = s then 1 else 0) := by
    simp only [V, Matrix.of_apply, f.injective.extend_apply]
  let K : Matrix (Fin n) (Fin n) ℤ := Matrix.of <|
    Function.extend f (fun p l => if p.2 = Fin.last t ∧ l = f (p.1, 0)
      then -u p.1 else 0) (fun _ _ => 0)
  have hw (r : Fin k) (j : Fin (t+1)) (l : Fin n) :
      K (f (r,j)) l = if j = Fin.last t ∧ l = f (r, 0) then -u r else 0 := by
    simp only [K, Matrix.of_apply, f.injective.extend_apply]
  refine ⟨K, path_rank _ V (fun r => f (r, 0)) ?_ (fun r s => by rw [hv, v0, one_mul])⟩
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  by_cases hh : ∃ p, f p = i
  · obtain ⟨⟨r,j⟩, rfl⟩ := hh
    cases j using Fin.lastCases with
    | last =>
      have hA : (A * V) (f (r, Fin.last t)) s = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        suffices hz : A (f (r, Fin.last t)) l = 0 by rw [hz, zero_mul]
        by_contra hn
        obtain ⟨r', j', e, _⟩ := he _ _ hn
        exact (Fin.castSucc_lt_last j').ne (Prod.mk.inj (f.injective e)).2
      have hk : (K * V) (f (r, Fin.last t)) s = -u r * V (f (r, 0)) s := by
        rw [row_product K V _ (f (r, 0)), hw, ite_eq_left ⟨rfl, rfl⟩]
        intro l hl
        by_contra hne
        simp [hw, hne] at hl
      rw [hA, hk, hv, hv, hu, v0]
      ring
    | cast j =>
      have hk : (K * V) (f (r, j.castSucc)) s = 0 := by
        simp [Matrix.mul_apply, hw, (Fin.castSucc_lt_last j).ne]
      have hA : (A * V) (f (r, j.castSucc)) s =
          a r j * V (f (r, j.succ)) s := by
        apply row_product
        intro l hl
        obtain ⟨r', j', e, e'⟩ := he _ _ hl
        obtain ⟨er, ej⟩ := Prod.mk.inj (f.injective e)
        rw [er, Fin.castSucc_inj.mp ej] at e'
        exact e'.symm
      have hs' : (a r j)^2 = 1 := hs _ _
      rw [hk, hA, hv, hv, vs]
      linear_combination -d * v r j.castSucc * (if r = s then 1 else 0) * hs'
  · have hz (l : Fin n) : A i l = 0 := by
      by_contra ha
      obtain ⟨r, j, hi, _⟩ := he _ _ ha
      exact hh ⟨(r, j.castSucc), hi⟩
    simp [Matrix.mul_apply, V, K, Function.extend_apply' _ _ i hh, hz]

end ATG
