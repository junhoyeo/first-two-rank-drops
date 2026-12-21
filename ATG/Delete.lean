module

public import ATG.Model
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! Deleting any k diagonal entries attains absolute error √k. -/

namespace ATG

open Matrix Finset

/-- The unwrapped diagonal construction, including the cases k = 0 and k = n. -/
theorem delete_upper {n k : ℕ} (b q : ℕ) (hk : k ≤ n) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank + k ≤ n ∧
        error ((2 : ℤ)^q) Z K = Real.sqrt (k : ℝ) := by
  let s := univ.map (Fin.castLEEmb hk)
  have hs : s.card = k := by simp [s]
  let Z := diagonal (fun i => if i ∈ s then (0 : ℝ) else 1)
  refine ⟨Z, 0, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨if i = j ∧ i ∉ s then (2 : ℤ)^b else 0, ?_⟩
    by_cases hij : i = j <;> by_cases hi : i ∈ s <;>
      simp [Z, hij, hi]
  · have hr : Z.rank ≤ sᶜ.card := by
      apply Matrix.rank_le_card_of_support_subset
      rw [Function.support_subset_iff']
      intro i hi
      have h : i ∈ s := by simpa using hi
      funext j
      simp [Z, Matrix.row_apply, Matrix.diagonal_apply, h]
    rw [Finset.card_compl, Fintype.card_fin, hs] at hr
    omega
  · have he (i : Fin n) :
        ∑ j, (Z i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2 =
          if i ∈ s then (1 : ℝ) else 0 := by
      rw [Fintype.sum_eq_single i]
      · by_cases h : i ∈ s <;> simp [Z,h]
      · intro j hj
        simp [Z, one_apply, hj.symm]
    unfold error
    simp only [Matrix.zero_apply, Int.cast_zero, mul_zero, sub_zero, he]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]

end ATG
