module

public import ATG.RatePerturb.Halve

@[expose] public section

/-!
# Triangular reduction and the shift

Iterate binary column reduction until the determinant is odd. Right
multiplication by the shift then contributes only strictly upper
triangular terms in the original coordinates.
-/

namespace ATG.RatePerturb
open Matrix Finset

variable {n : ℕ}

theorem reduce (A : Matrix (Fin n) (Fin n) ℤ) (H : ℝ) (hH : 0 ≤ H)
    (hA : Bounded A H) (ha : A.det ≠ 0) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℝ),
      ¬ Even B.det ∧ Bounded B H ∧ T.IsUpperTriangular ∧
      B.map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) * T := by
  by_cases he : Even A.det
  · obtain ⟨A',U,hd,hb,hu,heq⟩ := halve A H hH hA he
    have hn : A'.det ≠ 0 := by
      intro h
      exact ha (by rw [hd,h,mul_zero])
    obtain ⟨B,V,hodd,hB,hv,hV⟩ := reduce A' H hH hb hn
    refine ⟨B, U * V, hodd, hB, hu.mul hv, ?_⟩
    rw [hV, heq, Matrix.mul_assoc]
  · exact ⟨A, 1, he, hA, blockTriangular_one, (Matrix.mul_one _).symm⟩
termination_by A.det.natAbs
decreasing_by
  rw [hd, Int.natAbs_mul]
  have hp := Int.natAbs_ne_zero.mpr hn
  norm_num
  omega

def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

theorem shift_bound (B : Matrix (Fin n) (Fin n) ℤ) (H : ℝ) (hH : 0 ≤ H)
    (hB : Bounded B H) (i j : Fin n) :
    |((B * shift n) i j : ℝ)| ≤ ((n : ℝ)+1)^n * H := by
  by_cases hj : j.val = 0
  · have hz : (B * shift n) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      simp [shift,hj]
    rw [hz, Int.cast_zero, abs_zero]
    positivity
  · let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by unfold k; simp; omega
    have he : (B * shift n) i j = B i k := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single k]
      · simp [shift,hk]
      · intro l hl
        have hn : l.val + 1 ≠ j.val := by omega
        simp [shift,hn]
    rw [he]
    exact (hB i k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp) k.isLt.le) hH)

theorem shift_odd (hn : 0 < n) :
    ((Int.castRingHom (ZMod 2)).mapMatrix (shift n)).adjugate ≠ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let F := (Int.castRingHom (ZMod 2)).mapMatrix (shift (n+1))
    have hi : F.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove = 1 := by
      ext i j
      simp [F, RingHom.mapMatrix_apply, shift, Fin.succAbove_zero,
        Matrix.one_apply, Fin.ext_iff]
    intro he
    have hzero : F.adjugate 0 (Fin.last n) = 0 :=
      congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 2) => M 0 (Fin.last n)) he
    rw [adjugate_fin_succ_eq_det_submatrix, hi, det_one, mul_one] at hzero
    exact ((isUnit_one.neg.pow _).ne_zero) hzero

theorem shift_det (A B : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℝ)
    (ht : T.IsUpperTriangular)
    (he : B.map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) * T)
    (t : ℤ) : (t • A + B * shift n).det = (t • A).det := by
  let φ := Int.castRingHom ℝ
  let S := φ.mapMatrix (shift n)
  have hstrict (i j : Fin n) (h : j ≤ i) : (T * S) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [ht hk, zero_mul]
    · have hne : k.val + 1 ≠ j.val := by omega
      simp [S, RingHom.mapMatrix_apply, shift, hne]
  let D := (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hd : D.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [D, one_apply, h.ne']
  have hu : (D + T * S).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [Matrix.add_apply, hd h, hstrict i j h.le, add_zero]
  have hdet : (D + T * S).det = D.det := by
    rw [det_of_isUpperTriangular hu, det_of_isUpperTriangular hd]
    apply Finset.prod_congr rfl
    intro i _
    rw [Matrix.add_apply, hstrict i i le_rfl, add_zero]
  have ha : φ.mapMatrix (t • A) = φ.mapMatrix A * D := by
    unfold D
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]
  have hb : φ.mapMatrix B = φ.mapMatrix A * T := he
  apply (Int.cast_injective (α := ℝ))
  change φ _ = φ _
  rw [RingHom.map_det, RingHom.map_det, map_add, map_mul, ha, hb, Matrix.mul_assoc,
    ← Matrix.mul_add, Matrix.det_mul, Matrix.det_mul, hdet]

end ATG.RatePerturb
