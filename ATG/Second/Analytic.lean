module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar estimates for the second rank loss

The defect function vanishes on squared singular values at most one.
Its linear lower bound at 3/2 controls rows with positive diagonal.
-/

namespace ATG.Second

open Real Finset

noncomputable def defect (u : ℝ) : ℝ := if u ≤ 1 then 0 else u - 1 - log u

theorem defect_nonneg (u : ℝ) : 0 ≤ defect u := by
  unfold defect
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (log_le_sub_one_of_pos (by linarith))

theorem defect_mono : Monotone defect := by
  intro u v huv
  by_cases hu : u ≤ 1
  · rw [show defect u = 0 by simp [defect, hu]]
    exact defect_nonneg v
  have hu' : 0 < u := by linarith
  have hv : 0 < v := hu'.trans_le huv
  have h := log_le_sub_one_of_pos (div_pos hv hu')
  rw [log_div hv.ne' hu'.ne'] at h
  have hd : v / u - 1 ≤ v - u := by
    rw [sub_le_iff_le_add, div_le_iff₀ hu']
    nlinarith
  simp only [defect, hu, (show ¬ v ≤ 1 by linarith), ite_false]
  linarith

/-- The estimate for the rows of Y at positive diagonal coordinates. -/
theorem defect_tangent {u : ℝ}  :
    u - 1 ≤ 3 * defect u + 1/4 := by
  by_cases h : u ≤ 1
  · linarith [defect_nonneg u]
  have hpos : 0 < u := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hpos (show (0 : ℝ) < 3/2 by norm_num))
  rw [log_div hpos.ne' (by norm_num), log_div (by norm_num) (by norm_num)] at hlog
  simp only [defect, h, ite_false]
  linarith [log_two_gt_d9, log_three_lt_d9]

private theorem log_four_le {d : ℝ} (hd : 4 ≤ d) :
    1.38 ≤ log d ∧ log d ≤ d/4 + 0.4 := by
  have h := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hd
  have hpos : 0 < d := by linarith
  have hh := log_le_sub_one_of_pos (div_pos hpos (show (0 : ℝ) < 4 by norm_num))
  rw [log_div hpos.ne' (by norm_num)] at hh
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

/-- Loss in the upper bound for the spectral contribution of the second
invariant factor is absorbed by the cost of a singular direction. -/
theorem exceptional_constant {d : ℝ} (hd : 4 ≤ d) :
    4 + 2 * log d + 2*d/log d < d^2 := by
  obtain ⟨hl,hu⟩ := log_four_le hd
  have h₁ : 2*d/log d ≤ 3*d/2 := by
    rw [div_le_iff₀ (show 0 < log d by linarith)]
    nlinarith
  nlinarith

/-- Numerical inequality above the quarter grid. -/
theorem large_constant {d δ : ℝ} (hd : 8 ≤ d) (hδ : 1 ≤ δ) :
    3/2 + (19*δ + 4*log d + 1)/(3*d) < δ*log d + log 2 := by
  have h := Real.log_le_log (show (0 : ℝ) < 8 by norm_num) hd
  have hpos : 0 < d := by linarith
  have hh := log_le_sub_one_of_pos (div_pos hpos (show (0 : ℝ) < 8 by norm_num))
  rw [log_div hpos.ne' (by norm_num)] at hh
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hl : 2.07 ≤ log d := by linarith [log_two_gt_d9]
  have hu : log d ≤ d/8 + 1.1 := by linarith [log_two_lt_d9]
  have h₁ : 2.07 * δ ≤ δ * log d := by nlinarith
  have h₂ : (19*δ + 4*log d + 1)/(3*d) < 2.07*δ + 0.69 - 3/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (sub_nonneg.mpr hd)]
  linarith [log_two_gt_d9]



/-- Bound the part of the energy of E accounted for by the singular direction. -/
theorem defect_direction {d x : ℝ} (hd : 4 ≤ d) (hx : 0 ≤ x) :
    d^2*x - defect ((d+1)^2*x) ≤ log d := by
  have hd0 : 0 < d := by linarith
  by_cases hu : (d+1)^2*x ≤ 1
  · have h := (log_four_le hd).1
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2*d+1 by linarith) hx,
      defect_nonneg ((d+1)^2*x)]
  have hp : 0 < (d+1)^2*x := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp hd0)
  rw [log_div hp.ne' hd0.ne'] at h
  have hq : (d+1)^2*x/d ≤ (2*d+1)*x := by
    rw [div_le_iff₀ hd0]
    have h' : (d+1)^2 ≤ (2*d+1)*d := by nlinarith
    exact (mul_le_mul_of_nonneg_right h' hx).trans_eq (by ring)
  simp only [defect, hu, ite_false]
  linarith

/-- Integrality of a nonzero maximal minor gives a lower bound on the
product of the positive squared singular values. The top singular value
also pays for the squared norm of the image of any unit vector. -/
theorem rank_defect {r : ℕ} (σ : Fin r → ℝ)
    (hσ : ∀ i, 0 < σ i) (hprod : 1 ≤ ∏ i, σ i) {z : ℝ}
    (hmax : 1 < z → ∃ i, z ≤ σ i) :
    (r : ℝ) + defect z ≤ ∑ i, σ i := by
  have hlog := log_nonneg hprod
  rw [Real.log_prod (fun i _ => (hσ i).ne')] at hlog
  have hs (i : Fin r) : 0 ≤ σ i - 1 - log (σ i) :=
    sub_nonneg.mpr (log_le_sub_one_of_pos (hσ i))
  have ht : defect z ≤ ∑ i, (σ i - 1 - log (σ i)) := by
    by_cases hz : z ≤ 1
    · simp only [defect, hz, ite_true]
      exact sum_nonneg fun i _ => hs i
    obtain ⟨i,hi⟩ := hmax (lt_of_not_ge hz)
    have hi' : ¬ σ i ≤ 1 := by linarith
    apply (defect_mono hi).trans
    simp only [defect, hi', ite_false]
    exact single_le_sum (f := fun i => σ i - 1 - log (σ i)) (fun j _ => hs j) (mem_univ i)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at ht
  linarith

/-- The numerical trace estimate for the main case. Here β are the
squared singular values of Y restricted to rows of positive diagonal
and σ are the positive squared singular values of (A-I) on those rows. -/
theorem trace_estimate {d δ χ s T x : ℝ} {k r : ℕ}
    (hd : 4 ≤ d) (hχ : χ ≤ 1) (hks : (k : ℝ) ≤ s)
    (ht : T ≤ d + s + δ - χ) (hx : 0 ≤ x)
    (β : Fin k → ℝ) (hβ : ∑ i, defect (β i) ≤ δ)
    (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) (hprod : 1 ≤ ∏ i, σ i)
    (hmax : 1 < (d+1)^2*x → ∃ i, (d+1)^2*x ≤ σ i)
    (hr : (k : ℝ) - χ - δ ≤ r)
    (hn : ∑ i, σ i = (∑ i, β i) - (k : ℝ) + d^2*x - 2*(s-k)) :
    T ≤ d + δ + 4/3*(4*δ + log d) + 1/3 := by
  have h₁ := rank_defect σ hσ hprod hmax
  have h₂ := defect_direction hd hx
  have h₃ := sum_le_sum (s := univ) (fun (i : Fin k) _ => defect_tangent (u := β i))
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum] at h₃
  linarith

/-- The exceptional case bound, with no assumptions on the size of the ambient matrix. -/
theorem exceptional_bound {t d S r j a : ℝ}
    (hd : 4 ≤ d) (hs : S < d^2) (hr : r ≤ S + 2*log d) (hj : j ≤ 1 + r/2)
    (ha : t * log d < a) (hv : a < log d + (j*log d + S/d)) :
    2*t < S + d^2 := by
  have hd0 : 0 < d := by linarith
  have hl : 0 < log d := log_pos (by linarith)
  have hs' : S/d < d := by rw [div_lt_iff₀ hd0]; nlinarith
  have ht : t < 2 + S/2 + log d + d/log d := by
    apply (mul_lt_mul_iff_left₀ hl).mp
    rw [add_mul, div_mul_cancel₀ _ hl.ne']
    nlinarith [mul_le_mul_of_nonneg_right hj hl.le, mul_le_mul_of_nonneg_right hr hl.le]
  have hc := exceptional_constant hd
  rw [mul_div_assoc] at hc
  linarith

end ATG.Second
