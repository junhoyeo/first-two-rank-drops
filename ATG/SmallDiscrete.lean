module

public import ATG.Support.Basic
public import ATG.SmallBound.Energy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
The integral diagonal bound for a connected block and its monotonicity in
the block order. A comparison of exponential tangents replaces differentiation.
-/

namespace ATG
open Matrix Finset

namespace SmallDiscrete
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal cannot spend the units already needed to connect the support. -/
theorem trace_bound [Nonempty ι] (A : Matrix ι ι ℤ) (hc : Support.Connected A) :
    A.trace + Fintype.card ι ≤ (Support.cost A : ℤ) + 1 := by
  have hgraph : Fintype.card ι ≤ Fintype.card (Support.Edge A) + 1 := by
    have := Support.kernel_bound hc
    omega
  have hlocal (i j : ι) :
      (if i = j then A i j else 0) + (Support.weight A i j : ℤ) ≤ (A i j)^2 := by
    by_cases h : i = j
    · subst j
      simp only [Support.weight, ne_eq, not_true_eq_false, false_and, ite_false, ite_true,
        Nat.cast_zero, add_zero]
      have : (A i i : ℤ) ≤ 0 ∨ 1 ≤ A i i := by omega
      rcases this with h | h <;> nlinarith
    · rw [ite_eq_right h, zero_add]
      have hw : (Support.weight A i j : ℤ) ≤ ((A i j).natAbs : ℤ)^2 :=
        by exact_mod_cast Support.weight_le A i j
      simpa only [Int.natCast_natAbs, sq_abs] using hw
  have hsum : A.trace + (Fintype.card (Support.Edge A) : ℤ) ≤ (Support.cost A : ℤ) := by
    rw [Support.card_edge, Support.cast_cost]
    have hs := Finset.sum_le_sum (s:=univ) (fun i _ =>
      Finset.sum_le_sum (s:=univ) (fun j _ => hlocal i j))
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.trace, Matrix.diag_apply, Nat.cast_sum] using hs
  omega

private theorem energy_identity (d : ℤ) (A : Matrix ι ι ℤ) :
    (∑ i, ∑ j, (((d • (1 : Matrix ι ι ℤ) + A) i j : ℤ) : ℝ)^2) =
      (Fintype.card ι : ℝ)*(d:ℝ)^2 + 2*d*(A.trace:ℝ) + (Support.cost A : ℝ) := by
  have hcost : (Support.cost A : ℝ) = ∑ i, ∑ j, (A i j : ℝ)^2 := by
    exact_mod_cast Support.cast_cost A
  have he (i j : ι) :
      (((d • (1 : Matrix ι ι ℤ) + A) i j : ℤ) : ℝ)^2 =
        (if i=j then ((d:ℝ)^2 + 2*d*(A i j : ℝ)) else 0) + (A i j:ℝ)^2 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split <;> ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcost,
    Matrix.trace, Matrix.diag_apply, Int.cast_sum]

private theorem energy_general (X : Matrix ι ι ℤ) (u : ℝ) (hu : 0 < u)
    (hdet : u^(Fintype.card ι) ≤ |(X.det:ℝ)|) :
    (Fintype.card ι:ℝ)*u^2 ≤ ∑ i, ∑ j, (X i j : ℝ)^2 := by
  let e := (Fintype.equivFin ι).symm
  let C := X.map (fun a => (a:ℝ))
  have ht : u^(Fintype.card ι) ≤ |(C.submatrix e e).det| := by
    rw [det_submatrix_equiv_self]
    rwa [Int.cast_det] at hdet
  apply (energy_lower _ u hu ht).trans_eq
  rw [← e.sum_comp (fun i => ∑ j, (X i j:ℝ)^2)]
  exact Finset.sum_congr rfl fun i _ => e.sum_comp (fun j => (X (e i) j:ℝ)^2)

/-- The bound before substituting the target order n. -/
theorem block_energy [Nonempty ι] (d : ℤ) (hd : 0 < d) (A : Matrix ι ι ℤ)
    (hc : Support.Connected A) (u : ℝ) (hu : 0 < u)
    (hdet : u^(Fintype.card ι) ≤ |(((d • (1 : Matrix ι ι ℤ) + A).det : ℤ):ℝ)|) :
    2*(d:ℝ)*((Fintype.card ι:ℝ)-1) + (Fintype.card ι:ℝ)*(u^2-(d:ℝ)^2) ≤
      (2*(d:ℝ)+1)*(Support.cost A:ℝ) := by
  have ht : (A.trace:ℝ) + (Fintype.card ι:ℝ) ≤ (Support.cost A:ℝ)+1 := by
    exact_mod_cast trace_bound A hc
  have he := energy_general _ u hu hdet
  rw [energy_identity] at he
  linarith [mul_le_mul_of_nonneg_left ht (Int.cast_pos.mpr hd : (0:ℝ)<d).le]

/-- For c > n the tangent inequality for exp gives an order comparison.
This proof works for arbitrary positive real block sizes. -/
theorem exp_order {c s n : ℝ} (hs : 0 < s) (hsn : s < n) (hn : n < c) :
    n * Real.exp (c/n) < s * Real.exp (c/s) := by
  have hn' := hs.trans hsn
  have hfactor : n < s * (c/s-c/n+1) := by
    have hp : 0 < (n-s)*(c-n) := mul_pos (sub_pos.mpr hsn) (sub_pos.mpr hn)
    field_simp
    linarith
  have h := mul_lt_mul_of_pos_right hfactor (Real.exp_pos (c/n))
  calc
    _ < s * ((c/s-c/n+1) * Real.exp (c/n)) := by rwa [← mul_assoc]
    _ ≤ s * (Real.exp (c/s-c/n) * Real.exp (c/n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le) hs.le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]


/-- The numerator expressed using the determinant radius rather than r_s. -/
noncomputable def numerator (d c s : ℝ) : ℝ :=
  2*d*(s-1) + s*(Real.exp (c/s)-d^2)

/-- Strict monotonicity, also for nonintegral orders in the same range. -/
theorem numerator_strict {d c s n : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsn : s < n) (hn : n < c) : numerator d c n < numerator d c s := by
  have hslope : 0 ≤ (n-s)*(d^2-2*d) := mul_nonneg (by linarith) (by nlinarith)
  unfold numerator
  linarith [exp_order hs hsn hn]

end SmallDiscrete

/-- The real-valued expression inside the ceiling of the discrete bound.
Its exponent is 2r_n/n, since r_n = q - b(n-1). -/
noncomputable def small_discrete_value (b q n : ℕ) : ℝ :=
  let d := (2:ℝ)^b
  (2*d*((n:ℝ)-1) + (n:ℝ)*d^2*((2:ℝ)^(2*((b+q:ℕ):ℝ)/n-2*(b:ℝ)) - 1)) /
    (2*d+1)

open SmallDiscrete

private theorem numerator_eq (b q n : ℕ) :
    small_discrete_value b q n =
      numerator ((2:ℝ)^b) (2*((b+q:ℕ):ℝ)*Real.log 2) n / (2*(2:ℝ)^b+1) := by
  have hr : (2:ℝ)^(2*(b:ℝ)) = ((2:ℝ)^b)^2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_cast
  have he : (2:ℝ)^(2*((b+q:ℕ):ℝ)/(n:ℝ)) =
      Real.exp (2*((b+q:ℕ):ℝ)*Real.log 2/n) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  unfold small_discrete_value numerator
  dsimp
  rw [Real.rpow_sub (by norm_num), hr, he]
  congr 1
  field_simp

/-- Reducing the order only strengthens the lower bound. -/
theorem small_discrete_mono (b q : ℕ) (hb : 0 < b) {s n : ℕ} (hs : 0 < s)
    (hsn : s ≤ n) (hq : b*n ≤ b+q) :
    small_discrete_value b q n ≤ small_discrete_value b q s := by
  rcases hsn.eq_or_lt with rfl | hsn
  · exact le_rfl
  rw [numerator_eq, numerator_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd : 2 ≤ (2:ℝ)^b := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ b from hb)
  apply (numerator_strict hd (by exact_mod_cast hs) (by exact_mod_cast hsn) _).le
  have h : (n:ℝ) ≤ ((b+q:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ b+q from (Nat.le_mul_of_pos_left n hb).trans hq)
  have hp : 0 < ((b+q:ℕ):ℝ) := by positivity
  have hl : 1 < 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_lt_mul_of_pos_right hl hp]

/-- Connected-block form of the discrete bound. The block is indexed by an
arbitrary finite type, and n may be any larger ambient order in the strip. -/
theorem small_discrete_block {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b q n : ℕ) (hb : 0 < b) (hn : Fintype.card ι ≤ n) (hq : b*n ≤ b+q)
    (A : Matrix ι ι ℤ) (hc : Support.Connected A)
    (hdet : (2:ℤ)^(b+q) ≤ |((2:ℤ)^b • (1 : Matrix ι ι ℤ)+A).det|) :
    ⌈small_discrete_value b q n⌉₊ ≤ Support.cost A := by
  let s := Fintype.card ι
  let u := Real.exp (((b+q:ℕ):ℝ)*Real.log 2/s)
  have hs : 0 < s := Fintype.card_pos
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu : u^s = (2:ℝ)^(b+q) := by
    unfold u
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hs'.ne', Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have hu2 : u^2 = Real.exp (2*((b+q:ℕ):ℝ)*Real.log 2/s) := by
    unfold u
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  apply Nat.ceil_le.mpr
  apply (small_discrete_mono b q hb hs hn hq).trans
  rw [numerator_eq, div_le_iff₀ (by positivity)]
  have he := block_energy ((2:ℤ)^b) (by positivity) A hc u (by unfold u; positivity)
    (by rw [show Fintype.card ι = s from rfl, hu]; exact_mod_cast hdet)
  rw [mul_comm (Support.cost A : ℝ)]
  simp only [Int.cast_pow, Int.cast_ofNat, hu2] at he
  exact he

/-- In the coordinates q = b(n−1)+r, the exponent is exactly 2r/n. -/
theorem small_discrete_value_eq (b r n : ℕ) (hn : 0 < n) :
    small_discrete_value b (b*(n-1)+r) n =
      let d := (2:ℝ)^b
      (2*d*((n:ℝ)-1) + (n:ℝ)*d^2*((2:ℝ)^(2*(r:ℝ)/n) - 1)) / (2*d+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : b+(b*(n-1)+r) = b*n+r := by
    rw [← add_assoc, add_comm b, ← Nat.mul_succ, show (n-1).succ = n by omega]
  have he : 2*((b+(b*(n-1)+r):ℕ):ℝ)/(n:ℝ)-2*(b:ℝ) = 2*(r:ℝ)/n := by
    rw [ht]
    push_cast
    field_simp
    ring
  unfold small_discrete_value
  rw [he]

end ATG
