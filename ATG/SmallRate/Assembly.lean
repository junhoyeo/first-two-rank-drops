module

public import ATG.SmallLimit
public import ATG.DetExpansion
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# Quantitative assembly of the small-dimension limit

Scale the rounded triangular factorization by an even integer and
perturb its columns to ensure that a cofactor is odd. An exact
determinant eliminates the linear part of the energy expansion.
-/

namespace ATG.SmallRate
open Matrix Filter Topology Asymptotics

variable {n : ℕ}

/-- Input supplied by integral triangular factorization on the grid 2^(-3j). -/
def Factors (n r : ℕ) (α : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, ∃ D : Matrix (Fin n) (Fin n) ℤ,
    D.det = (2:ℤ)^(3*j*n+r) ∧ ∀ i l,
    |(D i l : ℝ) / (2:ℝ)^(3*j) - (α • (1 : Matrix (Fin n) (Fin n) ℝ)) i l| ≤ L / (2:ℝ)^j

/-- An integral perturbation with a bound linear in the size of the matrix. -/
def Perturb (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix (Fin n) (Fin n) ℤ, A.det ≠ 0 →
    ∀ H : ℝ, 0 ≤ H → (∀ i j, |(A i j : ℝ)| ≤ H) →
      ∃ J : Matrix (Fin n) (Fin n) ℤ, (∀ i j, |(J i j : ℝ)| ≤ c * H) ∧
        ∀ t : ℤ, Even t → (t • A + J).det = (t • A).det ∧
          ∃ i j, Odd ((t • A + J).adjugate i j)

/-- Choose the full-scale integer matrix with exact determinant and odd cofactor. -/
theorem assemble (r : ℕ) (α : ℝ) (ha : 1 ≤ α)
    (hf : Factors n r α) (hp : Perturb n) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : ℕ, 0 < b →
      ∃ C : Matrix (Fin n) (Fin n) ℤ,
      C.det = (2:ℤ)^(b*n+r) ∧ (∃ i j, Odd (C.adjugate i j)) ∧
      ∀ i l, |(C i l : ℝ) / (2:ℝ)^b - (α • (1 : Matrix (Fin n) (Fin n) ℝ)) i l| ≤
        L / (2:ℝ)^((b-1)/4) := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨c,hc,hp⟩ := hp
  have hα : 0 < α := by linarith
  refine ⟨L + c*(L+α), by positivity, ?_⟩
  intro b hb
  let j := (b-1)/4
  have hj : 3*j < b := by dsimp [j]; omega
  have hscale : (2:ℝ)^j * (2:ℝ)^(3*j) ≤ (2:ℝ)^b := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [j]; omega)
  obtain ⟨D,hD,hclose⟩ := hf j
  let H := (L + α) * (2:ℝ)^(3*j)
  have hbound (i l : Fin n) : |(D i l : ℝ)| ≤ H := by
    have h1 : |(α • (1 : Matrix (Fin n) (Fin n) ℝ)) i l| ≤ α := by
      by_cases h : i = l <;> simp [h, abs_of_pos hα, hα.le]
    have h2 : L / (2:ℝ)^j ≤ L :=
      div_le_self hL.le (one_le_pow₀ (by norm_num))
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(3*j))).mp
    rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(3*j)), ← abs_div]
    have h3 := (abs_sub_abs_le_abs_sub _ _).trans ((hclose i l).trans h2)
    linarith
  obtain ⟨J,hJ,hpert⟩ := hp D (by rw [hD]; positivity) H (by dsimp [H]; positivity) hbound
  obtain ⟨hdet,hodd⟩ := hpert ((2:ℤ)^(b-3*j))
    (even_iff_two_dvd.mpr (dvd_pow_self _ (by omega)))
  refine ⟨(2:ℤ)^(b-3*j) • D + J, ?_, hodd, ?_⟩
  · rw [hdet, det_smul, Fintype.card_fin, hD, ← pow_mul, ← pow_add]
    congr 1
    rw [← add_assoc, ← add_mul, Nat.sub_add_cancel hj.le]
  intro i l
  have hJ' : |(J i l:ℝ) / (2:ℝ)^b| ≤ c*(L+α) / (2:ℝ)^j := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^b), div_le_div_iff₀
      (by positivity) (by positivity)]
    calc
      _ ≤ c * H * (2:ℝ)^j := mul_le_mul_of_nonneg_right (hJ i l) (by positivity)
      _ = c * (L+α) * (2^j*2^(3*j)) := by dsimp [H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hid : ((2:ℝ)^(b-3*j) * (D i l : ℝ)) / (2:ℝ)^b =
      (D i l : ℝ) / (2:ℝ)^(3*j) := by
    rw [div_eq_div_iff (by positivity) (by positivity),
      mul_comm ((2:ℝ)^(b-3*j)), mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, add_div, hid]
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (hclose i l) hJ')

/-- Exact expansion of the squared distance to the identity. -/
private theorem energy_identity (Y : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    SmallLimit.gap (α • 1 + Y)^2 =
      n * (α-1)^2 + 2*(α-1)*Y.trace + ∑ i, ∑ j, (Y i j)^2 := by
  unfold SmallLimit.gap
  rw [Real.sq_sqrt (by positivity)]
  have hrow (i : Fin n) :
      (∑ j, ((α • (1 : Matrix (Fin n) (Fin n) ℝ) + Y) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2) =
      (α-1)^2 + 2*(α-1)*Y i i + ∑ j, (Y i j)^2 := by
    have hentry (j : Fin n) :
        ((α • (1 : Matrix (Fin n) (Fin n) ℝ) + Y) i j -
          (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2 =
        (if i = j then (α-1)^2 + 2*(α-1)*Y i i else 0) + (Y i j)^2 := by
      by_cases h : i = j
      · subst j
        simp
        ring
      · simp [h]
    simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]

theorem energy_control (α : ℝ) (ha : 1 ≤ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∀ D : Matrix (Fin n) (Fin n) ℝ, D.det = α^n →
      (∀ i l, |D i l - (α • (1 : Matrix (Fin n) (Fin n) ℝ)) i l| ≤ u) →
      SmallLimit.gap D ^ 2 - n * (α-1)^2 ≤ K * u^2 := by
  have ha' : 0 < α := by linarith
  obtain ⟨K,hK,hE⟩ := ATG.det_second_order (n:=n) α ha'
  have hm : 0 ≤ α-1 := by linarith
  refine ⟨2*(α-1)*(K/α^(n-1)) + (n:ℝ)^2, by positivity, ?_⟩
  intro u hu h1 D hD h
  let Y := D - α • 1
  have herr : ∀ i j, |Y i j| ≤ u := h
  have hid : α • (1 : Matrix (Fin n) (Fin n) ℝ) + Y = D := add_sub_cancel _ _
  have hT := hE u hu h1 Y herr
  rw [hid, hD, sub_self, zero_sub, abs_neg] at hT
  have htrace : Y.trace ≤ (K/α^(n-1)) * u^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact (le_abs_self _).trans hT
  have hsq : ∑ i, ∑ j, (Y i j)^2 ≤ (n : ℝ)^2 * u^2 := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, u^2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
          sq_le_sq.mpr ((herr i j).trans (le_abs_self u)))
      _ = _ := by simp; ring
  rw [← hid, energy_identity]
  have ht := mul_le_mul_of_nonneg_left htrace (by positivity : 0 ≤ 2*(α-1))
  linarith

/-- Floors in the choice of precision have only a constant-factor effect. -/
private theorem scale_control (b : ℕ) (L : ℝ) :
    (L / (2:ℝ)^((b-1)/4))^2 ≤ 4 * L^2 * (Real.sqrt ((2:ℝ)^b))⁻¹ := by
  let j := (b-1)/4
  have hp : Real.sqrt ((2:ℝ)^b) ≤ 4 * ((2:ℝ)^j)^2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (2:ℝ)^(4+j*(2*2)) := pow_le_pow_right₀ (by norm_num) (by dsimp [j]; omega)
      _ = _ := by rw [pow_add, pow_mul, pow_mul, mul_pow]; norm_num
  rw [div_pow, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg L)]

/-- The squared-error convergence rate obtained from the three estimates. -/
theorem rate (r : ℕ) (hn : 0 < n) (α : ℝ) (ha : 1 ≤ α)
    (hpow : α^n = (2:ℝ)^r) (hcut : Real.sqrt n * (α-1) ≤ 1)
    (hf : Factors n r α) (hp : Perturb n) :
    (fun b : ℕ => first_error n b (b*(n-1)+r)^2 - n * (α-1)^2)
      =O[atTop] (fun b : ℕ => (Real.sqrt ((2:ℝ)^b))⁻¹) := by
  obtain ⟨L,hL,happrox⟩ := assemble r α ha hf hp
  obtain ⟨K,hK,hcontrol⟩ := energy_control (n:=n) α ha
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop L) |>.exists
  apply Asymptotics.IsBigO.of_bound (K * (4 * L^2))
  filter_upwards [eventually_ge_atTop (4*m+1)] with b hb
  have hu : L / (2:ℝ)^((b-1)/4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨C,hdet,hodd,hentries⟩ := happrox b (by omega)
  let D := ((2:ℝ)^b)⁻¹ • (Int.castRingHom ℝ).mapMatrix C
  have hD : D.det = α^n := by
    unfold D
    rw [det_smul, Fintype.card_fin, RingHom.mapMatrix_apply, Int.coe_castRingHom, ← Int.cast_det, hdet,
      Int.cast_pow, Int.cast_ofNat, hpow, pow_add, pow_mul, inv_pow,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hc := hcontrol _ (by positivity) hu D hD (by
    intro i l
    simpa only [D, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, div_eq_inv_mul] using hentries i l)
  have hupper : first_error n b (b*(n-1)+r) ≤ SmallLimit.gap D :=
    first_error_le_gap b r hn C hdet hodd
  obtain ⟨Z,K',hg,hr,herr⟩ := (first_error_isLeast b (b*(n-1)+r) hn).1
  have hlo := (small_error_lower b r hn α ha hpow Z K' hg hr).trans_eq herr
  rw [min_eq_right hcut] at hlo
  have hl0 : 0 ≤ Real.sqrt n * (α-1) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ha)
  have hs := pow_le_pow_left₀ hl0 hlo 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  have hup := pow_le_pow_left₀ (hl0.trans hlo) hupper 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs),
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
  exact ((sub_le_sub hup (le_refl _)).trans hc).trans
    (mul_le_mul_of_nonneg_left (scale_control b L) hK)

end ATG.SmallRate

