module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Rounding a triangular factor and controlling products entrywise. -/

namespace ATG.RateFactors

open Matrix Finset

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Entrywise absolute error bounded by one fixed multiple of the grid step. -/
def Fast (X : ℕ → Mat) (A : Mat) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ j i l, |X j i l - A i l| ≤ L / (2 : ℝ)^j

theorem const_fast (A : Mat) : Fast (fun _ => A) A := by
  refine ⟨1, one_pos, fun j i l => ?_⟩
  rw [sub_self, abs_zero]
  positivity

private theorem bound (A : Mat) : ∃ L : ℝ, 0 < L ∧ ∀ i l, |A i l| ≤ L := by
  let s := ∑ i, ∑ l, |A i l|
  have hs : 0 ≤ s := sum_nonneg fun i _ => sum_nonneg fun l _ => abs_nonneg _
  refine ⟨s + 1, by linarith, fun i l => ?_⟩
  have h1 : |A i l| ≤ ∑ u, |A i u| :=
    single_le_sum (f := fun u => |A i u|) (fun u _ => abs_nonneg _) (mem_univ l)
  have h2 : (∑ u, |A i u|) ≤ s :=
    single_le_sum (f := fun i => ∑ u, |A i u|) (fun a _ =>
      sum_nonneg fun u _ => abs_nonneg _) (mem_univ i)
  linarith

theorem Fast.mul {X Y : ℕ → Mat} {A B : Mat} (hx : Fast X A) (hy : Fast Y B) :
    Fast (fun j => X j * Y j) (A * B) := by
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨d,hd,hy⟩ := hy
  obtain ⟨a,ha,hA⟩ := bound A
  obtain ⟨b,hb,hB⟩ := bound B
  let L := c * (b+d) + a * d
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(n : ℝ)*L + 1, by positivity, fun j i l => ?_⟩
  have hp : 0 < (2:ℝ)^j := by positivity
  have hy' (u : Fin n) : |Y j u l| ≤ b + d := by
    calc
      _ = |B u l + (Y j u l - B u l)| := by rw [add_sub_cancel]
      _ ≤ |B u l| + |Y j u l - B u l| := abs_add_le _ _
      _ ≤ b + d := add_le_add (hB u l) ((hy j u l).trans
          (div_le_self hd.le (one_le_pow₀ (by norm_num))))
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (u : Fin n) : |X j i u * Y j u l - A i u * B u l| ≤ L / (2:ℝ)^j := by
    calc
      _ = |(X j i u - A i u) * Y j u l + A i u * (Y j u l - B u l)| := by ring_nf
      _ ≤ |X j i u - A i u| * |Y j u l| + |A i u| * |Y j u l - B u l| := by
        simpa only [abs_mul] using abs_add_le ((X j i u - A i u) * Y j u l)
          (A i u * (Y j u l - B u l))
      _ ≤ c / (2:ℝ)^j * (b+d) + a * (d / (2:ℝ)^j) := add_le_add
        (mul_le_mul (hx j i u) (hy' u) (abs_nonneg _) (by positivity))
        (mul_le_mul (hA i u) (hy j u l) (abs_nonneg _) ha.le)
      _ = _ := by unfold L; ring
  refine (Finset.sum_le_sum fun u _ => hh u).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le

noncomputable def rounded (A : Mat) (j : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i l => ⌊A i l * (2 : ℝ)^j⌋

noncomputable def normalized (A : Mat) (j : ℕ) : Mat :=
  ((2 : ℝ)^j)⁻¹ • (Int.castRingHom ℝ).mapMatrix (rounded A j)

theorem normalized_fast (A : Mat) : Fast (normalized A) A := by
  refine ⟨1, one_pos, fun j i l => ?_⟩
  let z := A i l * (2 : ℝ)^j
  have hp : 0 < (2:ℝ)^j := by positivity
  change |((2:ℝ)^j)⁻¹ * (⌊z⌋ : ℝ) - A i l| ≤ _
  rw [← div_eq_inv_mul, div_sub' hp.ne', abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [mul_comm ((2:ℝ)^j)]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one z], by linarith [Int.floor_le z]⟩

theorem det_rounded (A : Mat)
    (ht : A.IsUpperTriangular ∨ A.IsLowerTriangular) (hd : ∀ i, A i i = 1) (j : ℕ) :
    (rounded A j).det = (2:ℤ)^(j*n) := by
  have hdiag (i : Fin n) : rounded A j i i = (2:ℤ)^j := by
    simp only [rounded, Matrix.of_apply, hd, one_mul]
    exact_mod_cast (Int.floor_intCast (R := ℝ) ((2:ℤ)^j))
  have hdet : (rounded A j).det = ∏ i, rounded A j i i := by
    rcases ht with hu | hl
    · apply Matrix.det_of_isUpperTriangular
      intro i l h
      simp [rounded, hu h]
    · apply Matrix.det_of_isLowerTriangular
      intro i l h
      simp [rounded, hl h]
  rw [hdet]
  simp [hdiag, pow_mul]

end ATG.RateFactors
