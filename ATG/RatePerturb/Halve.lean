module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bounded triangular reduction at two

An even determinant gives a binary dependence between columns. Replace
the last participating column by half the sum of all participating
columns. This halves the absolute determinant. The columnwise bounds
`(n+1)^j H` are invariant, regardless of the number of steps.
-/

namespace ATG.RatePerturb
open Matrix Finset

variable {n : ℕ}

/-- Select the last column in a nonzero binary kernel vector. -/
private theorem relation (B : Matrix (Fin n) (Fin n) ℤ) (h : Even B.det) :
    ∃ (j : Fin n) (x v : Fin n → ℤ), x j = 1 ∧ (∀ k, x k = 0 ∨ x k = 1) ∧
      (∀ k, j < k → x k = 0) ∧ B *ᵥ x = (2 : ℤ) • v := by
  let φ := Int.castRingHom (ZMod 2)
  have hs : (B.map φ).det = 0 := by
    change (φ.mapMatrix B).det = 0
    rw [← RingHom.map_det]
    change (B.det : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp h
  obtain ⟨y,hy,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let x := fun i => ((y i).val : ℤ)
  have hx (i) : x i = 0 ∨ x i = 1 := by
    have := (y i).val_lt
    unfold x
    omega
  have he : φ ∘ x = y := by
    funext i
    simp [φ, x]
  have hd (i) : (2 : ℤ) ∣ (B *ᵥ x) i := by
    have hzero : φ ((B *ᵥ x) i) = 0 := by
      rw [RingHom.map_mulVec, he, hk]; rfl
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero
  choose v hv using hd
  let S := univ.filter (fun i => x i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, fun h => hi ?_⟩⟩
    rw [← he, Function.comp_apply, h, map_zero]; rfl
  let j := S.max' hS
  have hj : x j ≠ 0 := (mem_filter.mp (S.max'_mem hS)).2
  refine ⟨j, x, v, (hx j).resolve_left hj, hx, ?_, funext hv⟩
  intro k hlt
  by_contra hn
  exact hlt.not_ge (S.le_max' k (mem_filter.mpr ⟨mem_univ _, hn⟩))

/-- Higher numbered columns may be larger; halving a binary combination
with last coefficient one preserves this bound. -/
def Bounded (B : Matrix (Fin n) (Fin n) ℤ) (H : ℝ) : Prop :=
  ∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1)^j.val * H

private theorem bounded_step (B : Matrix (Fin n) (Fin n) ℤ) (H : ℝ) (hH : 0 ≤ H)
    (hB : Bounded B H) (j : Fin n) (x v : Fin n → ℤ)
    (hj : x j = 1) (hx : ∀ k, x k = 0 ∨ x k = 1)
    (hz : ∀ k, j < k → x k = 0) (hv : B *ᵥ x = (2 : ℤ) • v) :
    Bounded (B.updateCol j v) H := by
  intro i l
  by_cases hl : l = j
  · subst l
    rw [updateCol_self]
    have he : 2 * (v i : ℝ) =
        (B i j : ℝ) + ∑ k ∈ univ.erase j, (B i k : ℝ) * (x k : ℝ) := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) (congrFun hv i)
      simp only [mulVec_apply_eq_sum, Int.cast_sum, Int.cast_mul, Pi.smul_apply,
        smul_eq_mul, Int.cast_ofNat] at hh
      rw [← hh, ← Finset.add_sum_erase _ _ (mem_univ j), hj, Int.cast_one, mul_one]
    let S := univ.erase j
    have hs : |∑ k ∈ S, (B i k : ℝ) * (x k : ℝ)| ≤ ((n : ℝ)+1)^j.val * H := by
      by_cases h0 : j.val = 0
      · have hsum : ∑ k ∈ S, (B i k : ℝ) * (x k : ℝ) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hne : k ≠ j := (mem_erase.mp hk).1
          rw [hz k (by omega), Int.cast_zero, mul_zero]
        rw [hsum, abs_zero]
        positivity
      let L := ((n : ℝ)+1)^(j.val - 1) * H
      have hL : 0 ≤ L := by unfold L; positivity
      have hl (k) (hk : k ∈ S) : |(B i k : ℝ) * (x k : ℝ)| ≤ L := by
        rcases hx k with h | h
        · rw [h, Int.cast_zero, mul_zero, abs_zero]; exact hL
        · have hne : k ≠ j := (mem_erase.mp hk).1
          have hlt : ¬j < k := fun hlt => by have := hz k hlt; omega
          rw [h, Int.cast_one, mul_one]
          exact (hB i k).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by simp) (by omega)) hH)
      have hcard : (S.card : ℝ) ≤ (n : ℝ)+1 := by
        have hc := S.card_le_univ
        rw [Fintype.card_fin] at hc
        exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)
      calc
        _ ≤ ∑ k ∈ S, |(B i k : ℝ) * (x k : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ S, L := Finset.sum_le_sum hl
        _ = (S.card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ)+1) * L := mul_le_mul_of_nonneg_right hcard hL
        _ = _ := by
          unfold L
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have h := (abs_add_le _ _).trans (add_le_add (hB i j) hs)
    change |(B i j : ℝ) + ∑ k ∈ univ.erase j, (B i k : ℝ) * (x k : ℝ)| ≤ _ at h
    rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  · rw [updateCol_ne hl]
    exact hB i l

/-- A single triangular column replacement. -/
theorem halve (B : Matrix (Fin n) (Fin n) ℤ) (H : ℝ) (hH : 0 ≤ H)
    (hB : Bounded B H) (h : Even B.det) :
    ∃ (B' : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℝ),
      B.det = 2 * B'.det ∧ Bounded B' H ∧ T.IsUpperTriangular ∧
      B'.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ) * T := by
  obtain ⟨j,x,v,hj,hx,hz,hv⟩ := relation B h
  let y := fun k => (x k : ℝ) / 2
  let U := (1 : Matrix (Fin n) (Fin n) ℝ).updateCol j y
  refine ⟨B.updateCol j v, U, ?_, bounded_step B H hH hB j x v hj hx hz hv, ?_, ?_⟩
  · have he : (fun k => ∑ i, x i • B k i) = (2 : ℤ) • v := by
      rw [← hv]
      funext k
      simp only [mulVec_apply_eq_sum, smul_eq_mul, mul_comm (x _)]
    have hd := det_updateCol_sum B j x
    rw [he, det_updateCol_smul, hj, one_smul] at hd
    exact hd.symm
  · intro i l hlt
    change l < i at hlt
    by_cases hl : l = j
    · subst l; simp [U, y, hz i hlt]
    · simp [U, hl, one_apply, hlt.ne']
  · let φ := Int.castRingHom ℝ
    have he : (B.map φ) *ᵥ y = φ ∘ v := by
      funext i
      have h := (RingHom.map_mulVec φ B x i).symm
      rw [hv, Pi.smul_apply, smul_eq_mul, map_mul] at h
      simp only [mulVec_apply_eq_sum, Function.comp_apply, Matrix.map_apply, y,
        ← mul_div_assoc, φ, Int.coe_castRingHom, Int.cast_ofNat] at h ⊢
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [h, ← div_eq_mul_inv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    unfold U
    rw [Matrix.mul_updateCol, Matrix.mul_one, he]
    ext i l
    by_cases hl : l = j
    · subst l; simp
    · simp [hl]

end ATG.RatePerturb
