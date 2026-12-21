module

public import ATG.RateFactors.Exact
public import ATG.RateFactors.Round

@[expose] public section

/-!
# Prescribed-determinant approximations at third-power grid denominators

Three rounded triangular factors preserve the determinant. The integral
signed shift is fixed throughout, so it costs no extra denominator bits.
-/

namespace ATG

open Matrix RateFactors

variable {n : ℕ}

private theorem shift_det (r : ℕ) (α : ℝ) (ha : α ≠ 0) (hpow : α^(n+1) = (2:ℝ)^r) :
    (shift (n := n) r).det = (2:ℤ)^r := by
  have hu : (upper (n:=n) α).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (upper_unit α).1]
    simp [(upper_unit α).2]
  have hl : (lower (n:=n) α).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (lower_unit α).1]
    simp [(lower_unit α).2]
  have hv : (tail (n:=n) α).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (tail_unit α).1]
    simp [(tail_unit α).2]
  have he := congrArg Matrix.det (exact_product r α ha hpow)
  simp only [Matrix.det_mul, hu, hl, hv, one_mul, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, hpow] at he
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_det, Int.cast_pow, Int.cast_ofNat]
  exact he

private theorem normalized_product (j : ℕ) (U L V : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℤ) :
    normalized U j * (normalized L j * normalized V j) * (Int.castRingHom ℝ).mapMatrix S =
      ((2:ℝ)^(3*j))⁻¹ • (Int.castRingHom ℝ).mapMatrix
        (rounded U j * (rounded L j * rounded V j) * S) := by
  simp only [normalized, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show 3*j = j+(j+j) by omega, pow_add, pow_add, mul_inv, mul_inv, _root_.mul_assoc]

/-- Approximate `α I` uniformly at speed `2⁻ʲ`, while preserving its
determinant exactly on the grid with denominator `2^(3j)`. -/
theorem rate_factors {n : ℕ} (hn : 0 < n) (r : ℕ) (α : ℝ) (ha : 1 ≤ α)
    (hpow : α^n = (2:ℝ)^r) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, ∃ D : Matrix (Fin n) (Fin n) ℤ,
      D.det = (2:ℤ)^(3*j*n+r) ∧ ∀ i l,
        |(D i l : ℝ) / (2:ℝ)^(3*j) - (α • (1 : Matrix (Fin n) (Fin n) ℝ)) i l| ≤
          L / (2:ℝ)^j := by
  cases n with
  | zero => omega
  | succ n =>
    have ha' : α ≠ 0 := (lt_of_lt_of_le zero_lt_one ha).ne'
    let U := upper (n:=n) α
    let B := lower (n:=n) α
    let V := tail (n:=n) α
    let S := shift (n:=n) r
    have hx := ((normalized_fast U).mul ((normalized_fast B).mul (normalized_fast V))).mul
      (const_fast ((Int.castRingHom ℝ).mapMatrix S))
    change Fast _ (upper α * (lower (n:=n) α * tail α) *
      (Int.castRingHom ℝ).mapMatrix (shift (n:=n) r)) at hx
    rw [exact_product r α ha' hpow] at hx
    obtain ⟨L,hL,he⟩ := hx
    refine ⟨L,hL,fun j => ⟨rounded U j * (rounded B j * rounded V j) * S, ?_, ?_⟩⟩
    · have hu := det_rounded U (.inl (upper_unit α).1) (upper_unit α).2 j
      have hl := det_rounded B (.inr (lower_unit α).1) (lower_unit α).2 j
      have hv := det_rounded V (.inl (tail_unit α).1) (tail_unit α).2 j
      have hs : S.det = (2:ℤ)^r := shift_det r α ha' hpow
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hu, hl, hv, hs,
        ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    · intro i l
      specialize he j i l
      dsimp only at he
      rw [normalized_product, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at he
      exact he

end ATG
