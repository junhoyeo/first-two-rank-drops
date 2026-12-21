module

public import ATG.Multiplicity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The singular endpoint

At squared error exactly one, a singular decoded matrix is a scaled
projection. Its correction from the identity has rank one. Every lift
therefore differs by rank at most one from a scalar multiple of a matrix
congruent to the identity.
-/

namespace ATG

open Matrix Finset

variable {n : ℕ}

/-- Equality in the summed row inequalities determines the whole matrix.
Clear the denominator `s = vᵀv` and sum the squared residuals directly. -/
private theorem endpoint_outer (d : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) = d^2) (v : Fin n → ℤ)
    (hk : (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) *ᵥ v = 0) :
    (∑ j, (v j)^2) • (-A) = d • vecMulVec v v := by
  let s := ∑ j, (v j)^2
  rw [add_mulVec, Matrix.smul_mulVec, one_mulVec] at hk
  have row (i : Fin n) :
      ∑ j, (s * A i j + d * v i * v j)^2 =
        s^2 * (∑ j, (A i j)^2) - s * d^2 * (v i)^2 := by
    have hi : ∑ j, A i j * v j = -(d * v i) :=
      eq_neg_of_add_eq_zero_right (congrFun hk i)
    calc
      _ = ∑ j, (s^2 * (A i j)^2 + 2*s*d*v i * (A i j*v j) +
            (d*v i)^2 * (v j)^2) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, hi]
        change s^2 * _ + 2*s*d*v i * -(d * v i) + (d*v i)^2 * s = _
        ring
  have total : ∑ i, ∑ j, (s * A i j + d * v i * v j)^2 = 0 := by
    simp_rw [row]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm]
    change s^2 * d^2 - s * d^2 * s = 0
    ring
  ext i j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp total i (mem_univ _)
  have h := (Finset.sum_sq_eq_zero_iff _ _).mp hz j (mem_univ _)
  change s * (-A i j) = d * (v i * v j)
  rw [mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_right h]

/-- The lift of the unperturbed matrix has full rank: a deficit would
force `M` to divide the determinant of the identity. -/
private theorem endpoint_full (d M : ℤ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hd : d ≠ 0) (hM : 2 ≤ M) :
    ((d • ((1 : Matrix (Fin n) (Fin n) ℤ) + M • K)).map (fun z => (z : ℝ))).rank = n := by
  let X := (1 : Matrix (Fin n) (Fin n) ℤ) + M • K
  have he : (d • X).map (fun z => (z : ℝ)) = (d : ℝ) • X.map (fun z => (z : ℝ)) := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hd))]
  apply le_antisymm (Matrix.rank_le_width _)
  by_contra! h
  have hdiv := dvd_pow_rank 1 K M 1 h
  rw [pow_one, det_one] at hdiv
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
  omega

/-- At the singular endpoint the correction has rank at most one, so
adding it to any lift of the scalar matrix costs at most one rank. -/
private theorem endpoint_lift (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hd : d ≠ 0) (hM : 2 ≤ M)
    (hr : ((-A).map (fun z => (z : ℝ))).rank ≤ 1) :
    n ≤ ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      (d*M) • K).map (fun z => (z : ℝ))).rank + 1 := by
  let B := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K
  let X := B.map (fun z => (z : ℝ))
  let Y := (-A).map (fun z => (z : ℝ))
  have he : X + Y = (d • ((1 : Matrix (Fin n) (Fin n) ℤ) + M • K)).map
      (fun z => (z : ℝ)) := by
    have he' : B + -A = d • ((1 : Matrix (Fin n) (Fin n) ℤ) + M • K) := by
      rw [smul_add, smul_smul]
      unfold B
      rw [add_right_comm, add_neg_cancel_right]
    rw [← he']
    ext i j
    simp [X, Y]
  have hle : (X + Y).rank ≤ X.rank + Y.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [he, endpoint_full d M K hd hM] at hle
  exact hle.trans (Nat.add_le_add_left hr _)

/-- If `C = d I + A` is singular at energy `d²`, it is a scaled projection
of corank one, and even after arbitrary wraps the corank is at most one. -/
theorem endpoint (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hd : d ≠ 0) (hM : 2 ≤ M) (hm : (∑ i, ∑ j, (A i j)^2) = d^2)
    (hs : (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det = 0) :
    (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A)^2 =
        d • (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
    ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).map (fun z => (z : ℝ))).rank + 1 = n ∧
    n ≤ ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      (d*M) • K).map (fun z => (z : ℝ))).rank + 1 := by
  let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let s := ∑ j, (v j)^2
  have hs' : s ≠ 0 := by
    intro hz
    exact hv (funext fun i => (Finset.sum_sq_eq_zero_iff _ _).mp hz i (mem_univ _))
  have hout : s • (-A) = d • vecMulVec v v := endpoint_outer d A hm v hk
  have hCA : C * A = 0 := by
    have h : s • (C * -A) = 0 := by
      rw [← Matrix.mul_smul, hout, Matrix.mul_smul, mul_vecMulVec, hk,
        zero_vecMulVec, smul_zero]
    simpa using (smul_eq_zero.mp h).resolve_left hs'
  have hr : ((-A).map (fun z => (z : ℝ))).rank ≤ 1 := by
    let w := fun i => (v i : ℝ)
    have he : (s : ℝ) • (-A).map (fun z => (z : ℝ)) = vecMulVec ((d : ℝ) • w) w := by
      ext i j
      have h := congrArg (fun a : ℤ => (a : ℝ)) (congrArg (fun B => B i j) hout)
      simpa [vecMulVec_apply, w, mul_assoc] using h
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hs' : (s : ℝ) ≠ 0)), he]
    exact Matrix.rank_vecMulVec_le _ _
  refine ⟨?_, ?_, endpoint_lift d M A K hd hM hr⟩
  · change C ^ 2 = d • C
    rw [sq, show C * C = C * (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A) from rfl,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hCA, add_zero]
  · have hfull := endpoint_lift d M A 0 hd hM hr
    rw [smul_zero, add_zero] at hfull
    refine le_antisymm ?_ hfull
    let R := C.map (fun z => (z : ℝ))
    have hdet : R.det = 0 := by
      unfold R
      rw [← Int.cast_det, show C.det = 0 from hs, Int.cast_zero]
    obtain ⟨u, hu, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hne : LinearMap.ker R.mulVecLin ≠ ⊥ := by
      intro hz
      have hmem : u ∈ LinearMap.ker R.mulVecLin := LinearMap.mem_ker.mpr hker
      rw [hz] at hmem
      exact hu (by simpa using hmem)
    have he := R.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
    exact (Nat.add_le_add_left (Submodule.one_le_finrank_iff.mpr hne) _).trans he.le

end ATG
