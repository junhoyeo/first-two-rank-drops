module

public import ATG.SmallTwo.Sieve

@[expose] public section

/-! Counting the pairs tested by the trace/skew sieve. -/

namespace ATG.SmallTwo

/-- A finite rectangle enclosing all trace/skew pairs retained by the sieve. -/
noncomputable def searchBox (d : ℤ) : Finset (ℤ × ℤ) :=
  let t := ⌊2*Real.sqrt 2*d⌋
  Finset.Icc (t-3) (t+4) ×ˢ Finset.Icc 0 ⌊Real.sqrt (20*d)⌋

/-- The two-square predicate need only be checked inside this rectangle. -/
theorem window_mem_box {d T h : ℤ} (hw : Window d T h) (hh : 0 ≤ h) :
    (T,h) ∈ searchBox d := by
  obtain ⟨ht, hsq⟩ := hw
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  unfold searchBox
  dsimp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨?_,?_⟩, hh, Int.le_floor.mpr (Real.le_sqrt_of_sq_le ?_)⟩
  · have h : ⌊2 * Real.sqrt 2 * (d:ℝ)⌋ < T+4 := by
      apply (Int.cast_lt (R:=ℝ)).mp
      push_cast
      linarith [Int.floor_le (2*Real.sqrt 2*(d:ℝ))]
    dsimp
    omega
  · have h : T < ⌊2 * Real.sqrt 2 * (d:ℝ)⌋+5 := by
      apply (Int.cast_lt (R:=ℝ)).mp
      push_cast
      linarith [Int.lt_floor_add_one (2*Real.sqrt 2*(d:ℝ))]
    dsimp
    omega
  · dsimp
    exact_mod_cast hsq.le

/-- At most eight traces and floor(sqrt(20d))+1 skew values per trace. -/
theorem searchBox_card (d : ℤ) :
    (searchBox d).card = 8 * (⌊Real.sqrt (20*d)⌋.toNat + 1) := by
  unfold searchBox
  dsimp
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h : 0 ≤ ⌊Real.sqrt (20*d)⌋ := Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  congr 1 <;> omega

end ATG.SmallTwo
