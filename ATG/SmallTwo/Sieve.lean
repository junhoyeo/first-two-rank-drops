module

public import ATG.SmallTwo.Integral
public import ATG.OddLift

@[expose] public section

/-! Exact minimization on the integer grid, using the short trace/skew sieve. -/

namespace ATG.SmallTwo

/-- Include the cost of deleting one entry as well as the trace/skew candidates. -/
def Sieve (d : ℤ) : Set ℤ :=
  {m | m = d^2 ∨ ∃ T h : ℤ, Window d T h ∧ Pass d T h ∧ objective d T h = m}

private theorem sufficient {d a c e f : ℤ} {b : ℕ} (hd : d = (2:ℤ)^b)
    (hdet : a*f-c*e = 2*d^2) (ho : Primitive a c e f) :
    Possible d (2*d^2) (cost d a c e f) := by
  apply from_matrix
  have he : 2*d^2 = (2:ℤ)^(b*2+1) := by rw [hd, pow_succ (2:ℤ) (b*2), pow_mul]; ring
  rw [he]
  apply odd_lift _ _ _ (odd_adjugate ho)
  rw [← he, Matrix.det_fin_two]
  exact dvd_of_eq hdet.symm

theorem sieve_possible {b : ℕ} {d m : ℤ} (hd : d = (2:ℤ)^b) (hm : m ∈ Sieve d) :
    Possible d (2*d^2) m := by
  rcases hm with rfl | ⟨T,h,_,hp,rfl⟩
  · exact delete _ _
  obtain ⟨a,c,e,f,hdet,ho,he⟩ := decode hp
  rw [← he]
  exact sufficient hd hdet ho

private theorem small_cutoff {d : ℤ} (hd : 0 < d) (hu : d ≤ 8) :
    ((d^2:ℤ):ℝ) < cutoff d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu' : (d:ℝ) ≤ 8 := by exact_mod_cast hu
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hlt : Real.sqrt 2 < 17/12 := by nlinarith [Real.sqrt_nonneg 2]
  unfold cutoff
  push_cast
  have hsq : (2 * Real.sqrt 2 * (d:ℝ))^2 = 8*(d:ℝ)^2 := by
    linarith [congrArg (fun x : ℝ => x*(d:ℝ)^2) hs]
  linarith [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hd'),
    mul_le_mul_of_nonneg_right hu' hd'.le]

private theorem witness {b : ℕ} {d : ℤ} (hd : d = (2:ℤ)^b) (hb : 2 ≤ b) :
    ∃ m : ℤ, Possible d (2*d^2) m ∧ (m:ℝ) < cutoff d ∧ m < d^2 := by
  by_cases hl : 4 ≤ b
  · have hd' : 16 ≤ d := by
      rw [hd]
      exact pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hl
    obtain ⟨a,c,e,f,ht,ho,hc,hm⟩ := large_witness hd'
    exact ⟨_, sufficient hd ht ho, hc, hm⟩
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · subst d
    refine ⟨cost 4 5 1 (-2) 6, sufficient (b:=2) rfl (by decide) (by unfold Primitive; decide),
      lt_trans ?_ (small_cutoff (d:=4) (by decide) (by decide)), by decide⟩
    norm_num [cost]
  · subst d
    refine ⟨cost 8 11 2 2 12, sufficient (b:=3) rfl (by decide) (by unfold Primitive; decide),
      lt_trans ?_ (small_cutoff (d:=8) (by decide) (by decide)), by decide⟩
    norm_num [cost]

/-- The least integer cost is exactly the least value retained by the sieve. -/
theorem integer_minimum {b : ℕ} (hb : 0 < b) (d : ℤ) (hd : d = (2:ℤ)^b) :
    ∃ m : ℤ, IsLeast (Sieve d) m ∧ IsLeast {m | Possible d (2*d^2) m} m ∧
      (m < d^2 ↔ 2 ≤ b) := by
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := Possible d (2*d^2))
    ⟨0, fun _ h => nonneg h⟩ ⟨_, delete _ _⟩
  have hle : m ≤ d^2 := hmin _ (delete _ _)
  have hd' : 0 < d := hd.symm ▸ (show 0 < (2:ℤ)^b by positivity)
  have hw : (m:ℝ) < cutoff d ∧ (m < d^2 ↔ 2 ≤ b) := by
    by_cases h : 2 ≤ b
    · obtain ⟨k,hk,hc,hl⟩ := witness hd h
      have hmk := hmin k hk
      exact ⟨lt_of_le_of_lt (Int.cast_le.mpr hmk) hc, iff_of_true (hmk.trans_lt hl) h⟩
    · have hd2 : d = 2 := by rw [hd, show b=1 by omega, pow_one]
      rw [hd2] at hm hle ⊢
      exact ⟨lt_of_le_of_lt (Int.cast_le.mpr hle) (small_cutoff (by decide) (by decide)),
        iff_of_false (not_lt.mpr (two_impossible hm)) h⟩
  refine ⟨m, ⟨?_, fun _ h => hmin _ (sieve_possible hd h)⟩,
    ⟨hm, fun _ h => hmin _ h⟩, hw.2⟩
  rcases hle.eq_or_lt with h | h
  · exact Or.inl h
  obtain ⟨a,c,e,f,ht,ho,hc⟩ := necessary hd' hm h
  have heven : 2 ∣ d := by
    rw [hd]
    exact dvd_pow_self _ hb.ne'
  obtain ⟨hp,he⟩ := encode heven ht ho
  have heq := he.symm.trans hc
  exact Or.inr ⟨_, _, short_window hd' hp (by rw [heq]; exact hw.1), hp, heq⟩

end ATG.SmallTwo
