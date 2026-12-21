module

public import ATG.SmallComponent
public import ATG.SmallLimit
public import ATG.SmallDiscrete
public import ATG.Cofactor

@[expose] public section

namespace ATG.SmallSearch
open Matrix Finset Support

variable {n : ℕ}

private theorem det_ne_real (d : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : (∑ i, ∑ j, (A i j)^2) < d^2) :
    (d • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk
  have hpos : 0 < ∑ j, (v j)^2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  apply (mul_lt_mul_of_pos_right h hpos).not_ge
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := congrFun hk i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    Pi.zero_apply] at hi
  rw [← mul_pow, eq_neg_of_add_eq_zero_left hi, neg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v

theorem shifted_det_pos (d : ℤ) (hd : 0 < d) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (cost A : ℤ) < d^2) : 0 < (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det := by
  let B := A.map (fun a => (a:ℝ))
  let f := fun x : ℝ => ((d:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + x • B).det
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h0 : 0 < f 0 := by simp [f]; positivity
  have h1 : f 1 = ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A).det : ℝ) := by
    rw [Int.cast_det]
    simp only [f, one_smul]
    congr 1
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Int.cast_add, Int.cast_mul, Matrix.one_apply, Int.cast_ite, Int.cast_zero, Int.cast_one]
  have hc : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hpos : 0 < f 1 := by
    by_contra! hneg
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hneg,h0.le⟩)
    apply det_ne_real d (x • B) _ he
    have hm : (∑ i, ∑ j, (B i j)^2) < (d:ℝ)^2 := by
      rw [cast_cost] at h
      simp only [B, Matrix.map_apply]
      exact_mod_cast h
    apply lt_of_le_of_lt _ hm
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx.1 hx.2)
  rw [h1] at hpos
  exact_mod_cast hpos

def feasible (n b q : ℕ) : Set ℕ := {m | ∃ A : Matrix (Fin n) (Fin n) ℤ,
  1 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) ∧ cost A = m}

theorem minimum (b q : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, IsLeast (feasible n b q) m ∧ m ≤ ((2:ℕ)^b)^2 ∧
      ((2:ℝ)^b)^2 * first_error n b q ^ 2 = m := by
  have hd : 0 < (2:ℤ)^b := by positivity
  have hd' : 0 < (2:ℝ)^b := by positivity
  have hleast := first_error_isLeast b q hn
  obtain ⟨A,K,hdet,herr⟩ := (model_iff (n:=n) _ _ hd _).mp hleast.1
  rw [← pow_add] at hdet
  rw [← cast_cost] at herr
  push_cast at herr
  have hcost : ((2:ℝ)^b)^2 * first_error n b q ^ 2 = cost A := by
    rw [← herr, div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  refine ⟨cost A, ⟨⟨A,(smith_singular_iff _ _).mpr ⟨K,hdet⟩,rfl⟩, ?_⟩, ?_, hcost⟩
  · rintro m ⟨B,hB,rfl⟩
    obtain ⟨L,hL⟩ := (smith_singular_iff _ _).mp hB
    rw [pow_add] at hL
    have hupper : first_error n b q ≤ Real.sqrt (cost B) / (2:ℝ)^b := by
      apply hleast.2
      exact (model_iff (n:=n) _ _ hd _).mpr ⟨B,L,hL,by rw [← cast_cost]; push_cast; rfl⟩
    rw [← herr, div_le_div_iff_of_pos_right hd'] at hupper
    exact_mod_cast (Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ (cost B : ℝ))).mp hupper
  · have hupper := hleast.2 (small_delete b q hn)
    rw [← herr, div_le_one hd', Real.sqrt_le_iff] at hupper
    exact_mod_cast hupper.2

end ATG.SmallSearch

