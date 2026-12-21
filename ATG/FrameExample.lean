module

public import ATG.FrameExample.Rows
public import ATG.Frames
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Cost nine in dimension three

Only the two pivot rows of a normalized frame are needed for the lower
bound. The displayed witness supplies the reverse inequality.
-/

namespace ATG

open Matrix Frames Finset

namespace FrameExample

private theorem lower (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : 2 ≤ smithCount (2+1) ((2:ℤ)^2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + A)) :
    9 ≤ Support.cost A := by
  obtain ⟨f,X,hf,hX⟩ := Frames.normalize 2 1 A h
  obtain ⟨e,he⟩ := frame_reorder (by decide : 2 ≤ 3) f
  let i := f 0
  let j := f 1
  let l := e (Sum.inr 0)
  have hsum (g : Fin 3 → ℤ) : ∑ a, g a = g i + g j + g l := by
    rw [← Equiv.sum_comp e g, Fintype.sum_sum_type]
    change (∑ a : Fin 2, g (e (Sum.inl a))) + (∑ a : Fin 1, g (e (Sum.inr a))) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_one, he, he]
  have hx (a : Fin 3) (b : Fin 2) :
      (A a i : ZMod 8) * ((1 : Matrix (Fin 2) (Fin 2) (ZMod 8)) 0 b) +
      (A a j : ZMod 8) * ((1 : Matrix (Fin 2) (Fin 2) (ZMod 8)) 1 b) +
      (A a l : ZMod 8) * (X l b) = -4 * X a b := by
    have hrow := hX a
    rw [← Equiv.sum_comp e (fun t => A a t • X t), Fintype.sum_sum_type] at hrow
    change (∑ t : Fin 2, A a (e (.inl t)) • X (e (.inl t))) +
      (∑ t : Fin 1, A a (e (.inr t)) • X (e (.inr t))) = _ at hrow
    rw [Fin.sum_univ_two, Fin.sum_univ_one, he, he, hf, hf] at hrow
    have hv := congrFun hrow b
    simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] at hv
    change _ = ((-(4:ℤ) : ℤ) : ZMod 8) * X a b at hv
    rw [Int.cast_neg,Int.cast_ofNat] at hv
    exact hv
  have hp : 9 ≤ (A i i)^2 + (A i j)^2 + (A i l)^2 +
                ((A j i)^2 + (A j j)^2 + (A j l)^2) := by
    apply two_rows _ _ _ _ _ _ (X l 0) (X l 1)
    · simpa [i, hf, Matrix.one_apply] using hx i 0
    · simpa [i, hf, Matrix.one_apply] using hx i 1
    · simpa [j, hf, Matrix.one_apply] using hx j 0
    · simpa [j, hf, Matrix.one_apply] using hx j 1
  have hs : (9:ℤ) ≤ (Support.cost A:ℤ) := by
    rw [Support.cast_cost, hsum, hsum, hsum]
    exact hp.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast hs

private def witness : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,-2; -2,0,1; 0,0,0]

private def vectors : Matrix (Fin 3) (Fin 2) (ZMod 8) := !![1,0; 0,1; 2,4]

private theorem upper :
    2 ≤ smithCount (2+1) ((2:ℤ)^2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + witness) ∧
    Support.cost witness = 9 := by
  refine ⟨smith_of_fits 2 1 (by decide) vectors Fin.castSucc ?_ witness ?_, ?_⟩
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;> decide
  · apply (fits_iff (p:=3) (2^2) vectors witness).mpr
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> decide
  · simp only [Support.cost, Fin.sum_univ_three]
    decide

end FrameExample

/-- The exact least squared grid cost is nine, or absolute error 3/4. -/
theorem frame_example :
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin 3) (Fin 3) ℝ, ∃ K : Matrix (Fin 3) (Fin 3) ℤ,
      Grid ((2:ℤ)^2) Z ∧ Z.rank + 2 ≤ 3 ∧ error ((2:ℤ)^1) Z K = e} (3/4) := by
  have he : Real.sqrt (9:ℝ) / (2:ℝ)^2 = 3/4 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [← he]
  apply (grid_cost_least 2 1 2 9).mp
  refine ⟨⟨_, FrameExample.upper⟩, ?_⟩
  rintro _ ⟨A,hA,rfl⟩
  exact FrameExample.lower A hA

end ATG

