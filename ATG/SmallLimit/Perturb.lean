module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
For a fixed invertible integral matrix, clear a growing power of two.
In Smith coordinates a single superdiagonal of ones changes neither
the determinant nor the limit, and leaves a unit maximal minor mod 2.
-/

namespace ATG.SmallLimit
open Matrix Module

variable {n : ℕ}

private theorem diagonalize (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    ∃ U U' V V' : Matrix (Fin n) (Fin n) ℤ, ∃ a : Fin n → ℤ,
      U' * U = 1 ∧ V' * V = 1 ∧ U' * A * V = diagonal a := by
  let B := Pi.basisFun ℤ (Fin n)
  have hi : Function.Injective A.mulVecLin := mulVec_injective_of_det_ne_zero hA
  let e := LinearEquiv.ofInjective A.mulVecLin hi
  obtain ⟨F, a, G, hg⟩ := Submodule.exists_smith_normal_form_of_rank_eq B
    (LinearMap.finrank_range_of_inj hi)
  let H := G.map e.symm
  have hv (j : Fin n) : A *ᵥ (H j) = a j • F j := by
    have h : e (H j) = G j := by simp [H]
    exact (congrArg Subtype.val h).trans (hg j)
  have hm : A * B.toMatrix H = B.toMatrix F * diagonal a := by
    ext i j
    rw [mul_diagonal]
    have hj := congrFun (hv j) i
    simpa only [mul_apply, Basis.toMatrix_apply, B, Pi.basisFun_repr,
      mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (a j)] using hj
  refine ⟨B.toMatrix F, F.toMatrix B, B.toMatrix H, H.toMatrix B, a,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Basis.toMatrix_mul_toMatrix_flip, one_mul]

private def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

private theorem shifted_det (a : Fin n → ℤ) (t : ℤ) :
    (t • diagonal a + shift n).det = (t • diagonal a).det := by
  have hl : (t • diagonal a + shift n).IsUpperTriangular := by
    intro i j h
    have hij : j < i := h
    have hne : i.val + 1 ≠ j.val := by omega
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      ite_eq_right hij.ne', mul_zero, shift, Matrix.of_apply, ite_eq_right hne, add_zero]
  have hr : (t • diagonal a).IsUpperTriangular := by
    intro i j h
    have hij : j < i := h
    simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply, ite_eq_right hij.ne', mul_zero]
  rw [det_of_isUpperTriangular hl, det_of_isUpperTriangular hr]
  simp only [Matrix.add_apply, shift, Matrix.of_apply, Nat.succ_ne_self, ↓reduceIte, add_zero]

private theorem shift_odd (hn : 0 < n) :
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

/-- The perturbation is independent of the even scale factor. -/
theorem perturbation (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    ∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ t : ℤ, Even t →
      (t • A + J).det = (t • A).det ∧ ∃ i j, Odd ((t • A + J).adjugate i j) := by
  obtain ⟨U,U',V,V',a,hu,hv,hm⟩ := diagonalize A hA
  refine ⟨U * shift n * V', ?_⟩
  intro t ht
  let C := t • A + U * shift n * V'
  have he : U' * C * V = t • diagonal a + shift n := by
    simp only [C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hm]
    rw [← Matrix.mul_assoc U' _ V', ← Matrix.mul_assoc U', hu, one_mul,
      Matrix.mul_assoc, hv, mul_one]
  constructor
  · have hc : (U' * C * V).det = (U' * (t • A) * V).det := by
      rw [he, shifted_det, Matrix.mul_smul, Matrix.smul_mul, hm]
    have hu' : U'.det ≠ 0 := by
      have h := congrArg Matrix.det hu
      rw [det_mul, det_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hv' : V.det ≠ 0 := by
      have h := congrArg Matrix.det hv
      rw [det_mul, det_one] at h
      exact right_ne_zero_of_mul_eq_one h
    simp only [det_mul] at hc
    exact mul_left_cancel₀ hu' (mul_right_cancel₀ hv' hc)
  · let φ := Int.castRingHom (ZMod 2)
    have hφ : φ.mapMatrix (t • diagonal a + shift n) = φ.mapMatrix (shift n) := by
      have ht' : φ t = 0 := by
        change (t : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact even_iff_two_dvd.mp ht
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul, ht', zero_mul, zero_add]
    by_contra! h
    apply shift_odd hn
    rw [← hφ, ← he, ← RingHom.map_adjugate, adjugate_mul_distrib, adjugate_mul_distrib,
      map_mul, map_mul]
    have hz : φ.mapMatrix C.adjugate = 0 := by
      ext i j
      change ((C.adjugate i j : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact even_iff_two_dvd.mp (not_not.mp (Int.not_even_iff_odd.not.mpr (h i j)))
    rw [hz, zero_mul, mul_zero]

end ATG.SmallLimit

