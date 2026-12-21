module

public import ATG.RankModel
public import ATG.Smith
public import ATG.Support.Basic

@[expose] public section

/-!
# From integer residual costs to real grid errors

For any requested rank loss, the achievable real errors are exactly
the square roots of the achievable integral costs divided by the grid
denominator. This correspondence preserves and reflects minima.
-/

namespace ATG

open Matrix

private theorem grid_cost_decode {n : ℕ} (b q k : ℕ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
      error ((2 : ℤ)^q) Z K = Real.sqrt (Support.cost A : ℝ) / (2 : ℝ)^b := by
  obtain ⟨A,ha,he⟩ := model_rank ((2 : ℤ)^b) ((2 : ℤ)^q) (by positivity) Z K hg
  refine ⟨A, (smith_iff _ _ _).mp ⟨K, ?_⟩, ?_⟩
  · rw [pow_add, Fintype.card_fin, ha]
    exact hr
  · rw [← he, ← Support.cast_cost, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]

private theorem grid_cost_mono (b : ℕ) :
    StrictMono (fun m : ℕ => Real.sqrt (m : ℝ) / (2 : ℝ)^b) := by
  intro x y hxy
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) (Nat.cast_lt.mpr hxy))
    (by positivity)

/-- The Smith-space test on the integral residual gives exactly the
achievable squared grid costs of matrices with the requested rank loss. -/
theorem grid_cost_iff {n : ℕ} (b q k m : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) ℤ,
      k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
        Support.cost A = m) ↔
    (∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank + k ≤ n ∧
        error ((2 : ℤ)^q) Z K = Real.sqrt (m : ℝ) / (2 : ℝ)^b) := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨K,hr⟩ := (smith_iff _ _ _).mpr hA
    rw [pow_add, Fintype.card_fin] at hr
    let d := (2 : ℤ)^b
    let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d * (2 : ℤ)^q) • K
    let Z := Matrix.of (fun i j => (C i j : ℝ) / (d : ℝ))
    have hd : 0 < d := by unfold d; positivity
    have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    have he (i j) : (d : ℝ) * Z i j = C i j := mul_div_cancel₀ _ hd'
    refine ⟨Z, K, fun i j => ⟨C i j, he i j⟩, ?_, ?_⟩
    · have hz : (d : ℝ) • Z = C.map (fun z => (z : ℝ)) := Matrix.ext he
      rw [← Matrix.rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero hd'), hz]
      exact hr
    · rw [scaled_error hd Z A K he, ← Support.cast_cost, Int.cast_natCast]
      simp only [d, Int.cast_pow, Int.cast_ofNat]
  · rintro ⟨Z,K,hg,hr,he⟩
    obtain ⟨A,hA,ha⟩ := grid_cost_decode b q k Z K hg hr
    exact ⟨A,hA,(grid_cost_mono b).injective (ha.symm.trans he)⟩

/-- Integer cost minimization and real error minimization are equivalent
for every dimension and rank budget, including empty feasible sets. -/
theorem grid_cost_least {n : ℕ} (b q k m : ℕ) :
    IsLeast {m : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      k ≤ smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧
        Support.cost A = m} m ↔
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank + k ≤ n ∧ error ((2 : ℤ)^q) Z K = e}
      (Real.sqrt (m : ℝ) / (2 : ℝ)^b) := by
  constructor
  · intro h
    refine ⟨(grid_cost_iff (n := n) b q k m).mp h.1, ?_⟩
    rintro _ ⟨Z,K,hg,hr,rfl⟩
    obtain ⟨A,hA,ha⟩ := grid_cost_decode b q k Z K hg hr
    rw [ha]
    exact (grid_cost_mono b).monotone (h.2 ⟨A,hA,rfl⟩)
  · intro h
    refine ⟨(grid_cost_iff (n := n) b q k m).mpr h.1, ?_⟩
    intro l hl
    exact (grid_cost_mono b).le_iff_le.mp (h.2 ((grid_cost_iff (n := n) b q k l).mp hl))

end ATG
