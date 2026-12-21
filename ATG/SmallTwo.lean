module

public import ATG.SmallTwo.Count

@[expose] public section

/-!
# Dimension two below the threshold

For q = b + 1 the trace/skew test in `SmallTwo.Sieve` computes the
exact squared grid cost. It improves on deletion exactly when b ≥ 2.
For q ≥ b + 2 no improvement is possible.
-/

namespace ATG

open SmallTwo

private theorem realize_minimum {d M m : ℤ} (hd : 0 < d)
    (h : IsLeast {z : ℤ | Possible d (d*M) z} m) :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, ∃ K : Mat,
      Grid d Z ∧ Z.rank < 2 ∧ error M Z K = e } (Real.sqrt (m:ℝ) / (d:ℝ)) := by
  constructor
  · obtain ⟨A,K,hs,he⟩ := h.1
    apply (model_iff (n:=2) d M hd _).mpr
    exact ⟨A,K,hs,by rw [he]⟩
  · intro e he
    obtain ⟨A,K,hs,rfl⟩ := (model_iff (n:=2) d M hd _).mp he
    apply div_le_div_of_nonneg_right _ (Int.cast_pos.mpr hd).le
    exact Real.sqrt_le_sqrt (Int.cast_le.mpr (h.2 (show Possible d (d*M)
      (∑ i, ∑ j, A i j ^ 2) from ⟨A,K,hs,rfl⟩)))

/-- The trace and skew sieve gives exactly the minimum in the real model.
Its integral cost is d² times the square of the least real error. -/
theorem small_two_exact (b : ℕ) (hb : 0 < b) :
    ∃ m : ℤ, IsLeast (Sieve ((2:ℤ)^b)) m ∧
      IsLeast { e : ℝ | ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, ∃ K : Mat,
        Grid ((2:ℤ)^b) Z ∧ Z.rank < 2 ∧ error ((2:ℤ)^(b+1)) Z K = e }
        (Real.sqrt (m:ℝ) / (2:ℝ)^b) ∧
      (Real.sqrt (m:ℝ) / (2:ℝ)^b < 1 ↔ 2 ≤ b) := by
  obtain ⟨m, hs, hm, hi⟩ := integer_minimum hb _ rfl
  have hd : 0 < (2:ℤ)^b := by positivity
  have he : (2:ℤ)^b * 2^(b+1) = 2*(2^b)^2 := by rw [pow_succ _ b]; ring
  have hr := realize_minimum (M:=(2:ℤ)^(b+1)) (m:=m) hd (by rw [he]; exact hm)
  push_cast at hr
  refine ⟨m,hs,hr,?_⟩
  have hd' : 0 < (2:ℝ)^b := by positivity
  rw [div_lt_one hd', Real.sqrt_lt (by exact_mod_cast (nonneg hm.1)) hd'.le]
  exact_mod_cast hi

/-- In dimension two, q ≥ b + 2 forces error one. -/
theorem small_two_exterior (b q : ℕ) (hq : b+2 ≤ q) :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, ∃ K : Mat,
      Grid ((2:ℤ)^b) Z ∧ Z.rank < 2 ∧ error ((2:ℤ)^q) Z K = e } 1 := by
  have hd : 0 < (2:ℤ)^b := by positivity
  have hN : 4*((2:ℤ)^b)^2 ≤ (2:ℤ)^b*2^q := by
    calc
      _ = (2:ℤ)^b*2^(b+2) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hq) hd.le
  have hr := realize_minimum (M:=(2:ℤ)^q) (m:=((2:ℤ)^b)^2) hd
    ⟨delete _ _, fun _ h => exterior hd hN h⟩
  rw [Int.cast_pow, Real.sqrt_sq (Int.cast_pos.mpr hd).le,
    div_self (Int.cast_pos.mpr hd).ne'] at hr
  exact hr

end ATG
