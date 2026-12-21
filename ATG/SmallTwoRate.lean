module

public import ATG.SmallTwo
public import ATG.Threshold
public import ATG.SmallLimit
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-! Quantitative endpoint estimates for the first rank drop in dimension two. -/

namespace ATG
open SmallTwo Filter Asymptotics

/-- A one-dimensional singular matrix can only achieve unit error or worse. -/
theorem small_one_exact (b q : ℕ) (hq : 0 < q) : first_error 1 b q = 1 := by
  have hp : (2:ℝ)^1 ≤ 2^q := pow_le_pow_right₀ (by norm_num) hq
  have he := small_exclusion b q (n:=1) (by decide) (by norm_num at hp ⊢; exact hp)
  simp only [Nat.sub_self, Nat.mul_zero, zero_add] at he
  exact (first_error_isLeast b q (n:=1) (by decide)).unique he

private theorem small_two_squared {b : ℕ} (hb : 0 < b) :
    ∃ m : ℤ, IsLeast (Sieve ((2:ℤ)^b)) m ∧
      first_error 2 b (b+1)^2 = (m:ℝ) / ((2:ℝ)^b)^2 := by
  obtain ⟨m,hs,hr,_⟩ := small_two_exact b hb
  have h := (first_error_isLeast b _ (n:=2) (by decide)).unique hr
  have hnonneg : 0 ≤ m := nonneg (sieve_possible rfl hs.1)
  exact ⟨m,hs,by rw [h, div_pow, Real.sq_sqrt (by exact_mod_cast hnonneg)]⟩

private theorem small_two_cutoff {b : ℕ} (hb : 4 ≤ b) {m : ℤ}
    (hm : IsLeast (Sieve ((2:ℤ)^b)) m) : (m:ℝ) < cutoff ((2:ℝ)^b) := by
  let d := (2:ℤ)^b
  have hd : 16 ≤ d := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hb
  obtain ⟨a,c,e,f,hdet,ho,hc,_⟩ := large_witness hd
  have hd2 : 2 ∣ d := dvd_pow_self _ (by omega : b ≠ 0)
  obtain ⟨hp, he⟩ := encode hd2 hdet ho
  have hw := short_window (by omega : 0 < d) hp (by rw [← he]; exact hc)
  have hl : m ≤ cost d a c e f := hm.2 (Or.inr ⟨_,_,hw,hp,he.symm⟩)
  have h := (Int.cast_le.mpr hl).trans_lt hc
  simpa only [d, Int.cast_pow, Int.cast_ofNat] using h

/-- The explicit O(1/d) estimate, with constant seven for d at least sixteen. -/
theorem small_two_rate_bound (b : ℕ) (hb : 4 ≤ b) :
    0 ≤ first_error 2 b (b+1)^2 - 2*(Real.sqrt 2 - 1)^2 ∧
      first_error 2 b (b+1)^2 - 2*(Real.sqrt 2 - 1)^2 < 7 / (2:ℝ)^b := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ha : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  constructor
  · obtain ⟨Z,K,hg,hr,he⟩ := (first_error_isLeast b (b+1) (n:=2) (by decide)).1
    have hl := small_error_lower b 1 (n:=2) (by decide) (Real.sqrt 2) ha
      (by rwa [pow_one]) Z K hg hr
    norm_num only [Nat.reduceSub, Nat.mul_one, Nat.cast_ofNat] at hl
    rw [min_eq_right (by nlinarith : Real.sqrt 2 * (Real.sqrt 2 - 1) ≤ 1), he] at hl
    have hpos := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr ha)
    have h := pow_le_pow_left₀ hpos hl 2
    rw [mul_pow, hsq] at h
    exact sub_nonneg.mpr h
  · obtain ⟨m,hm,he⟩ := small_two_squared (b:=b) (by omega)
    have hc := small_two_cutoff hb hm
    rw [he]
    set D := (2:ℝ)^b
    have hd : 0 < D := by unfold D; positivity
    unfold cutoff at hc
    field_simp
    linarith [congrArg (fun x : ℝ => x*D^2) hsq]

/-- The squared error converges with the sharper order 2^(-b) in dimension two. -/
theorem small_two_rate :
    (fun b : ℕ => first_error 2 b (b+1)^2 - 2*(Real.sqrt 2 - 1)^2)
      =O[atTop] (fun b : ℕ => ((2:ℝ)^b)⁻¹) := by
  apply Asymptotics.IsBigO.of_bound 7
  filter_upwards [eventually_ge_atTop 4] with b hb
  obtain ⟨hl,hu⟩ := small_two_rate_bound b hb
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact hu.le


/-- Exact integral costs of the five two-dimensional examples from the paper. -/
private theorem five_costs :
    IsLeast (Sieve 2) 4 ∧ IsLeast (Sieve 4) 10 ∧ IsLeast (Sieve 8) 33 ∧
    IsLeast (Sieve 16) 98 ∧ IsLeast (Sieve 32) 409 := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs : 1414/1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415/1000 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have lower (d T h : ℤ) (hp : Pass d T h) : 8*d^2 ≤ T^2+h^2 := by
    obtain ⟨_,_,x,y,hxy⟩ := hp
    nlinarith [sq_nonneg x, sq_nonneg y]
  refine ⟨⟨Or.inl (by decide), ?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · rintro m (rfl | ⟨T,h,_,hp,rfl⟩)
    · decide
    have hlo := lower _ _ _ hp
    unfold objective
    by_contra! hbad
    have ht : 6 ≤ T := by linarith
    nlinarith [sq_nonneg h]
  · refine Or.inr ⟨11,3, ⟨?_, by decide⟩,
      ⟨by decide, by decide, 1, 1, by decide⟩, by decide⟩
    norm_num [abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  · rintro m (rfl | ⟨T,h,_,hp,rfl⟩)
    · decide
    have hlo := lower _ _ _ hp
    unfold objective
    by_contra! hbad
    have ht : 11 ≤ T := by linarith
    have hu : T < 12 := by
      by_contra! h'
      nlinarith [sq_nonneg h]
    rw [show T=11 by omega] at hlo hbad
    have hh : h < 3 := by
      by_contra! h'
      nlinarith
    nlinarith [hp.1]
  · refine Or.inr ⟨23,0, ⟨?_, by decide⟩,
      ⟨by decide, by decide, 1, 4, by decide⟩, by decide⟩
    norm_num [abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  · rintro m (rfl | ⟨T,h,_,hp,rfl⟩)
    · decide
    have hlo := lower _ _ _ hp
    unfold objective
    by_contra! hbad
    have ht : 22 ≤ T := by linarith
    have hu : T < 23 := by
      by_contra! h'
      nlinarith [sq_nonneg h]
    rw [show T=22 by omega] at hlo hbad
    have hh : h < 6 := by
      by_contra! h'
      nlinarith
    nlinarith [hp.1]
  · refine Or.inr ⟨45,5, ⟨?_, by decide⟩,
      ⟨by decide, by decide, 1, 1, by decide⟩, by decide⟩
    norm_num [abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  · rintro m (rfl | ⟨T,h,_,hp,rfl⟩)
    · decide
    have hlo := lower _ _ _ hp
    unfold objective
    by_contra! hbad
    have ht : 45 ≤ T := by linarith
    have hu : T < 46 := by
      by_contra! h'
      nlinarith [sq_nonneg h]
    rw [show T=45 by omega] at hlo hbad
    have hh : h < 5 := by
      by_contra! h'
      nlinarith
    nlinarith [hp.1]
  · refine Or.inr ⟨91,0, ⟨?_, by decide⟩,
      ⟨by decide, by decide, 5, 8, by decide⟩, by decide⟩
    norm_num [abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  · rintro m (rfl | ⟨T,h,_,hp,rfl⟩)
    · decide
    have hlo := lower _ _ _ hp
    unfold objective
    by_contra! hbad
    have ht : 90 ≤ T := by linarith
    have hu : T < 91 := by
      by_contra! h'
      nlinarith [sq_nonneg h]
    have heq : T=90 := by omega
    rw [heq] at hlo hbad
    have hh : h < 11 := by
      by_contra! h'
      nlinarith
    have hh' : 10 ≤ h := by
      by_contra! h'
      nlinarith [hp.1]
    apply hp.2.1
    rw [heq,show h=10 by omega]
    decide

private theorem of_sieve_cost {b : ℕ} (hb : 0 < b) {m : ℤ}
    (hm : IsLeast (Sieve ((2:ℤ)^b)) m) :
    ((2:ℝ)^b)^2 * first_error 2 b (b+1)^2 = m := by
  obtain ⟨k,hk,he⟩ := small_two_squared hb
  rw [he, hk.unique hm, mul_div_cancel₀ _ (by positivity)]

theorem small_two_examples :
    4 * first_error 2 1 2 ^ 2 = 4 ∧
    16 * first_error 2 2 3 ^ 2 = 10 ∧
    64 * first_error 2 3 4 ^ 2 = 33 ∧
    256 * first_error 2 4 5 ^ 2 = 98 ∧
    1024 * first_error 2 5 6 ^ 2 = 409 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := five_costs
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := of_sieve_cost (b:=1) (m:=4) (by decide) (by norm_num; exact h₁)
    norm_num at h ⊢
    exact h
  · have h := of_sieve_cost (b:=2) (m:=10) (by decide) (by norm_num; exact h₂)
    norm_num at h ⊢
    exact h
  · have h := of_sieve_cost (b:=3) (m:=33) (by decide) (by norm_num; exact h₃)
    norm_num at h ⊢
    exact h
  · have h := of_sieve_cost (b:=4) (m:=98) (by decide) (by norm_num; exact h₄)
    norm_num at h ⊢
    exact h
  · have h := of_sieve_cost (b:=5) (m:=409) (by decide) (by norm_num; exact h₅)
    norm_num at h ⊢
    exact h

/-- The quarter-grid example with wrap spacing 16 in dimension three. -/
theorem small_three_opening : first_error 3 2 4 = Real.sqrt 2 / 4 := by
  have h := first_rank_drop (n:=3) 2 4 (by decide) (by decide) (by decide)
  have he := (first_error_isLeast 2 4 (n:=3) (by decide)).unique h
  rw [he]
  norm_num
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hu : Real.sqrt 2 / 4 ≤ 1 := by nlinarith [Real.sqrt_nonneg 2]
  exact hu

end ATG
