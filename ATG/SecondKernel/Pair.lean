module

public import ATG.Invertible
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The single exceptional direction below squared energy 2d²

A nonzero left kernel vector pairs nontrivially with every nonzero right
kernel vector. In fact, removing the right kernel direction costs d², and
an orthogonal left kernel direction would cost another d². Everything here
takes place over the integers.
-/

namespace ATG.Second

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Divide by the least positive integral linear combination of the entries. -/
theorem primitive_kernel (C : Matrix ι ι ℤ) (hs : C.det = 0) :
    ∃ u : ι → ℤ, (∃ w, u ⬝ᵥ w = 1) ∧ C *ᵥ u = 0 := by
  classical
  obtain ⟨x, hx, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let P := fun n : ℕ => 0 < n ∧ ∃ w, x ⬝ᵥ w = (n:ℤ)
  have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hex : ∃ n : ℕ, P n := ⟨(x ⬝ᵥ x).toNat, by omega, x, by omega⟩
  let g : ℤ := Nat.find hex
  obtain ⟨hp, w, hw⟩ := (show P (Nat.find hex) from Nat.find_spec hex)
  change x ⬝ᵥ w = g at hw
  have hg : 0 < g := by unfold g; omega
  have hdiv (i : ι) : g ∣ x i := by
    apply Int.dvd_of_emod_eq_zero
    have hl := Int.emod_lt_of_pos (x i) hg
    have hn := Int.emod_nonneg (x i) hg.ne'
    by_contra hne
    have hm : P (x i % g).toNat := by
      refine ⟨by omega, Pi.single i 1 - (x i / g) • w, ?_⟩
      rw [dotProduct_sub, dotProduct_single, mul_one, dotProduct_smul, hw,
        smul_eq_mul, mul_comm, Int.toNat_of_nonneg hn, Int.emod_def]
    have h := Nat.find_min' hex hm
    have hm' : g ≤ ((x i % g).toNat : ℤ) := Int.ofNat_le.mpr h
    omega
  choose u hu using hdiv
  have he : x = g • u := funext hu
  rw [he, smul_dotProduct, smul_eq_mul] at hw
  rw [he, Matrix.mulVec_smul] at hk
  refine ⟨u, ⟨w, mul_left_cancel₀ hg.ne' (hw.trans (mul_one g).symm)⟩, ?_⟩
  exact (smul_eq_zero.mp hk).resolve_left hg.ne'

omit [DecidableEq ι] in
theorem primitive_odd {u : ι → ℤ} (hu : ∃ w, u ⬝ᵥ w = 1) :
    ∃ i, Odd (u i) := by
  obtain ⟨w, hw⟩ := hu
  by_contra! h
  have hd : (2:ℤ) ∣ u ⬝ᵥ w :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
      (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp (h i))) _
  rw [hw] at hd
  omega

omit [DecidableEq ι] in
theorem primitive_ne {u : ι → ℤ} (hu : ∃ w, u ⬝ᵥ w = 1) : u ≠ 0 := by
  obtain ⟨w, hw⟩ := hu
  intro h
  simp [h] at hw

omit [DecidableEq ι] in
private theorem squares_pos {u : ι → ℤ} (hu : u ≠ 0) : 0 < ∑ i, (u i)^2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

/-- No nonzero left and right vectors can be orthogonal below the threshold. -/
theorem kernel_dot_ne (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u v : ι → ℤ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hl : v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0)
    (hr : (d • (1: Matrix ι ι ℤ) + A) *ᵥ u = 0) : v ⬝ᵥ u ≠ 0 := by
  intro ho
  let s := ∑ j, (u j)^2
  have hs : 0 < s := squares_pos hu
  let Y := s • A + d • vecMulVec u u
  rw [add_mulVec, Matrix.smul_mulVec, one_mulVec] at hr
  rw [vecMul_add, Matrix.vecMul_smul, vecMul_one] at hl
  have row (i : ι) :
      ∑ j, (Y i j)^2 = s^2 * (∑ j, (A i j)^2) - s*d^2*(u i)^2 := by
    have hi : ∑ j, A i j * u j = -(d * u i) :=
      eq_neg_of_add_eq_zero_right (congrFun hr i)
    calc
      _ = ∑ j, (s^2 * (A i j)^2 + 2*s*d*u i * (A i j*u j) +
            (d*u i)^2 * (u j)^2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change (s * A i j + d * (u i * u j))^2 = _
          ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, hi]
        change s^2 * _ + 2*s*d*u i * -(d * u i) + (d*u i)^2 * s = _
        ring
  have hY : ∑ j, ∑ i, (Y i j)^2 < (s*d)^2 := by
    rw [sum_comm]
    simp_rw [row]
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change s^2 * (∑ i, ∑ j, (A i j)^2) - s*d^2*s < (s*d)^2
    linarith only [mul_lt_mul_of_pos_left hm (sq_pos_of_pos hs)]
  have hleft : v ᵥ* Y = -(s*d) • v := by
    unfold Y
    rw [vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, vecMul_vecMulVec, ho,
      zero_smul, smul_zero, add_zero, eq_neg_of_add_eq_zero_right hl, smul_neg,
      smul_smul, neg_smul]
  apply (mul_lt_mul_of_pos_left hY (squares_pos hv)).not_ge
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ v (fun i => Y i j)
  have hh : (∑ i, v i * Y i j) = -(s*d)*v j := congrFun hleft j
  rw [hh, mul_pow, neg_sq, mul_comm ((s*d)^2)] at h
  exact h

/-- Choose a primitive integral pair spanning the kernel and its left analogue. -/
theorem kernel_pair (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2)
    (hs : (d • (1: Matrix ι ι ℤ) + A).det = 0) :
    ∃ u v : ι → ℤ, (∃ a, u ⬝ᵥ a = 1) ∧ (∃ w, v ⬝ᵥ w = 1) ∧ v ⬝ᵥ u ≠ 0 ∧
      v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0 ∧ (d • (1: Matrix ι ι ℤ) + A) *ᵥ u = 0 := by
  obtain ⟨u, hu, hr⟩ := primitive_kernel _ hs
  obtain ⟨v, hv, hl⟩ := primitive_kernel _ ((det_transpose _).trans hs)
  rw [mulVec_transpose] at hl
  exact ⟨u, v, hu, hv, kernel_dot_ne d A hm u v (primitive_ne hu) (primitive_ne hv) hl hr,
    hl, hr⟩

end ATG.Second
