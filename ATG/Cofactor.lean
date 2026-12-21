module

public import ATG.OddLift
public import ATG.Smith
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
## An exact cofactor test for the small-dimension search

This proof avoids assuming a Smith form. Necessity uses the adjugate
identity on a primitive kernel vector. For sufficiency we divide one
adjugate column by its common powers of two and apply the one-column lift.
-/
namespace ATG
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem divide_column (p s : ℕ) (C : Matrix ι ι ℤ) (v : ι → ℤ)
    (hv : ∀ i, (2 : ℤ)^(p+s) ∣ (C *ᵥ v) i) (j : ι)
    (hj : ¬(2 : ℤ)^(s+1) ∣ v j) :
    ∃ K : Matrix ι ι ℤ, (C + (2 : ℤ)^p • K).det = 0 := by
  induction s generalizing v with
  | zero =>
    rw [Nat.zero_add, pow_one] at hj
    exact lift_of_odd_kernel _ C v hv j (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hj))
  | succ s ih =>
    by_cases h : ∀ i, (2:ℤ) ∣ v i
    · choose w hw using h
      have he : v = (2:ℤ) • w := funext hw
      refine ih w (fun i => ?_) ?_
      · have ha := hv i
        rw [he, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Nat.add_assoc, pow_succ'] at ha
        exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp ha
      · rw [hw j, pow_succ', mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hj
        exact hj
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact lift_of_odd_kernel p C v
        (fun l => (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hv l)) i
        (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hi))

private theorem primitive_kernel (B : Matrix ι ι ℤ) (h : B.det = 0) :
    ∃ v : ι → ℤ, B *ᵥ v = 0 ∧ ∃ i, Odd (v i) := by
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  induction hsize : (v i).natAbs using Nat.strong_induction_on generalizing v with
  | h t ih =>
    by_cases h : ∀ j, (2:ℤ) ∣ v j
    · choose w hw using h
      have he : v = (2:ℤ) • w := funext hw
      rw [he, mulVec_smul, smul_eq_zero] at hk
      have hw' : w i ≠ 0 := by rw [hw i] at hi; exact right_ne_zero_of_mul hi
      have hlt : (w i).natAbs < t := by
        rw [hw i, Int.natAbs_mul] at hsize
        have hn := Int.natAbs_pos.mpr hw'
        norm_num at hsize
        omega
      exact ih _ hlt w (fun z => hw' (by rw [z]; rfl)) (hk.resolve_left (by decide)) hw' rfl
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨v,hk,j,Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hj)⟩

/-- If the exact power of two in det C is p+s, then the lift can lose
rank precisely if some cofactor survives reduction modulo 2^(s+1). -/
theorem cofactor_iff (p s : ℕ) (C : Matrix ι ι ℤ)
    (hd : (2:ℤ)^(p+s) ∣ C.det) (he : ¬ (2:ℤ)^(p+s+1) ∣ C.det) :
    (∃ K : Matrix ι ι ℤ, (C + (2:ℤ)^p • K).det = 0) ↔
      ∃ i j, ¬ (2:ℤ)^(s+1) ∣ C.adjugate i j := by
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨v,hv,i,hi⟩ := primitive_kernel _ hK
    by_contra! h
    have ha := congrArg (fun x => C.adjugate *ᵥ x) hv
    rw [add_mulVec, smul_mulVec, mulVec_add, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec, mulVec_smul, mulVec_zero] at ha
    have hh : C.det * v i = -((2:ℤ)^p * (C.adjugate *ᵥ (K *ᵥ v)) i) :=
      eq_neg_of_add_eq_zero_left (congrFun ha i)
    apply he
    apply (hi.isCoprime_two.symm.pow_left).dvd_of_dvd_mul_right
    rw [hh, dvd_neg, Nat.add_assoc, pow_add]
    apply mul_dvd_mul_left
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (h i j) _)
  · rintro ⟨i,j,hij⟩
    apply divide_column p s C (fun l => C.adjugate l j) _ i hij
    intro l
    change (2:ℤ)^(p+s) ∣ (C * C.adjugate) l j
    rw [mul_adjugate, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left hd _


/-- Positive binary lift dimension is equivalent to a singular integral lift. -/
theorem smith_singular_iff (p : ℕ) (C : Matrix ι ι ℤ) :
    1 ≤ smithCount p C ↔ ∃ K : Matrix ι ι ℤ, (C + (2:ℤ)^p • K).det = 0 := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := smith_exists_lift _ _ _ h
    refine ⟨K, ?_⟩
    by_contra hh
    have hne : ((C + (2:ℤ)^p • K).map (fun z => (z : ℝ))).det ≠ 0 := by
      rw [← Int.cast_det]
      exact Int.cast_ne_zero.mpr hh
    rw [Matrix.rank_of_det_ne_zero hne] at hK
    omega
  · rintro ⟨K,hK⟩
    obtain ⟨x,hx,i,hi⟩ := primitive_kernel _ hK
    rw [add_mulVec, smul_mulVec] at hx
    have hdiv (j) : (2:ℤ)^p ∣ (C *ᵥ x) j := by
      have hj : (C *ᵥ x) j = -((2:ℤ)^p * (K *ᵥ x) j) :=
        eq_neg_of_add_eq_zero_left (congrFun hx j)
      rw [hj,dvd_neg]
      exact dvd_mul_right _ _
    have hne : smithSpace p C ≠ ⊥ := by
      intro hz
      have hm : (fun j => (x j : ZMod 2)) ∈ smithSpace p C := ⟨x,hdiv,rfl⟩
      rw [hz, Submodule.mem_bot] at hm
      exact (Int.not_even_iff_odd.mpr hi) (ZMod.intCast_eq_zero_iff_even.mp (congrFun hm i))
    exact Submodule.one_le_finrank_iff.mpr hne

/-- Exact integer test on the determinant multiplier and one cofactor. -/
theorem smith_cofactor_iff (p : ℕ) (C : Matrix ι ι ℤ) (hd : 0 < C.det) :
    1 ≤ smithCount p C ↔ ∃ j : ℕ, 0 < j ∧ C.det = (j:ℤ)*2^p ∧
      ∃ i l, ¬(2:ℤ)^(1+j.factorization 2) ∣ C.adjugate i l := by
  have htest (j : ℕ) (hj : 0 < j) (he : C.det = (j : ℤ)*2^p) :
      1 ≤ smithCount p C ↔ ∃ i l, ¬(2:ℤ)^(1+j.factorization 2) ∣ C.adjugate i l := by
    have hval (r : ℕ) : (2:ℤ)^(p+r) ∣ C.det ↔ r ≤ j.factorization 2 := by
      rw [he, mul_comm, pow_add, mul_dvd_mul_iff_left (by positivity : (2:ℤ)^p ≠ 0)]
      exact_mod_cast Nat.prime_two.pow_dvd_iff_le_factorization (k:=r) hj.ne'
    have hx : ¬(2:ℤ)^(p + j.factorization 2 + 1) ∣ C.det := by
      rw [Nat.add_assoc, hval]
      omega
    rw [smith_singular_iff, cofactor_iff p _ C ((hval _).mpr le_rfl) hx, Nat.add_comm 1]
  constructor
  · intro hm
    have hdvd := (pow_dvd_pow (2:ℤ) (Nat.le_mul_of_pos_right p hm)).trans
      (smithCount_dvd_det p C)
    obtain ⟨u,hu⟩ := hdvd
    have hu' := pos_of_mul_pos_right (hu ▸ hd : 0 < (2:ℤ)^p * u) (by positivity : 0 ≤ (2:ℤ)^p)
    have he : C.det = (u.toNat : ℤ)*2^p := by rw [Int.toNat_of_nonneg hu'.le, mul_comm, hu]
    exact ⟨u.toNat, by omega, he, (htest _ (by omega) he).mp hm⟩
  · rintro ⟨j,hj,he,h⟩
    exact (htest _ hj he).mpr h

end ATG
