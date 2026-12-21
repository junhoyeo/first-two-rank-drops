module

public import ATG.SmallTwo.Window
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! Relating the two-square criterion to singular integral lifts. -/

namespace ATG.SmallTwo

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def Possible (d N m : ℤ) : Prop :=
  ∃ A K : Mat, (d • (1 : Mat) + A + N • K).det = 0 ∧
    (∑ i, ∑ j, A i j ^ 2) = m

theorem delete (d N : ℤ) : Possible d N (d^2) := by
  refine ⟨!![-d,0;0,0], 0, ?_, ?_⟩ <;>
    simp only [Matrix.det_fin_two, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply] <;> simp

theorem nonneg {d N m : ℤ} (hm : Possible d N m) : 0 ≤ m := by
  obtain ⟨A, _, _, rfl⟩ := hm
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem det_range {d a c e f : ℤ} (hd : 0 < d)
    (hc : cost d a c e f < d^2) : 0 < a*f-c*e ∧ a*f-c*e < 4*d^2 := by
  unfold cost at hc
  have ha : a < 2*d := by
    by_contra! h
    nlinarith [sq_nonneg c, sq_nonneg e, sq_nonneg (f-d)]
  have hf : f < 2*d := by
    by_contra! h
    nlinarith [sq_nonneg c, sq_nonneg e, sq_nonneg (a-d)]
  constructor
  · linarith [sq_nonneg (a+f-d), sq_nonneg (c-e)]
  · linarith [sq_nonneg (a-f), sq_nonneg (c+e), sq_nonneg d,
      mul_lt_mul_of_pos_right ha hd, mul_lt_mul_of_pos_right hf hd]

private theorem split_lift {d N m : ℤ} (hm : Possible d N m) :
    ∃ a c e f u v w z : ℤ, cost d a c e f = m ∧
      a*f-c*e = N * (c*w + e*v - a*z - f*u + N*(v*w-u*z)) := by
  obtain ⟨A,K,h,rfl⟩ := hm
  refine ⟨d+A 0 0, A 0 1, A 1 0, d+A 1 1, K 0 0, K 0 1, K 1 0, K 1 1, ?_, ?_⟩
  · simp [cost, Fin.sum_univ_two]
    ring
  · simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] at h
    simp at h
    linarith

theorem exterior {d N m : ℤ} (hd : 0 < d) (hN : 4*d^2 ≤ N)
    (hm : Possible d N m) : d^2 ≤ m := by
  by_contra! hl
  obtain ⟨a,c,e,f,u,v,w,z,rfl,h⟩ := split_lift hm
  obtain ⟨h₁,h₂⟩ := det_range hd hl
  have hdvd : N ∣ a*f-c*e := ⟨_, h⟩
  linarith [Int.le_of_dvd h₁ hdvd]

theorem necessary {d m : ℤ} (hd : 0 < d) (hm : Possible d (2*d^2) m)
    (hl : m < d^2) :
    ∃ a c e f : ℤ, a*f-c*e = 2*d^2 ∧ Primitive a c e f ∧ cost d a c e f = m := by
  obtain ⟨a,c,e,f,u,v,w,z,rfl,h⟩ := split_lift hm
  obtain ⟨h₁,h₂⟩ := det_range hd hl
  set j := c*w + e*v - a*z - f*u + 2*d^2*(v*w-u*z)
  have hpos : 0 < 2*d^2 := by positivity
  have hj : j = 1 := by
    have lo : 0 < j := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      rw [mul_zero, ← h]
      exact h₁
    have hi : j < 2 := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      rw [← h]
      linarith
    omega
  refine ⟨a,c,e,f, by rw [h, hj, mul_one], ?_, rfl⟩
  rintro ⟨⟨a',ha⟩,⟨c',hc⟩,⟨e',he⟩,⟨f',hf⟩⟩
  have hdiv : 2 ∣ j := by
    refine ⟨c'*w + e'*v - a'*z - f'*u + d^2*(v*w-u*z), ?_⟩
    unfold j
    rw [ha,hc,he,hf]
    ring
  omega

theorem odd_adjugate {a c e f : ℤ} (ho : Primitive a c e f) :
    ∃ i j, Odd ((!![a,c;e,f] : Mat).adjugate i j) := by
  have odd_of_ndvd (x : ℤ) (hx : ¬ 2 ∣ x) : Odd x := ⟨x/2, by omega⟩
  rw [Matrix.adjugate_fin_two_of]
  unfold Primitive at ho
  by_cases ha : 2 ∣ a
  · by_cases hc : 2 ∣ c
    · by_cases he : 2 ∣ e
      · exact ⟨0,0,odd_of_ndvd f (by omega)⟩
      · exact ⟨1,0,odd_of_ndvd (-e) (by omega)⟩
    · exact ⟨0,1,odd_of_ndvd (-c) (by omega)⟩
  · exact ⟨1,1,odd_of_ndvd a ha⟩

theorem from_matrix {d N a c e f : ℤ}
    (hl : ∃ K : Mat, ((!![a,c;e,f] : Mat) + N • K).det = 0) :
    Possible d N (cost d a c e f) := by
  obtain ⟨K,hK⟩ := hl
  refine ⟨!![a,c;e,f] - d • (1:Mat), K, by rwa [add_sub_cancel], ?_⟩
  simp only [Fin.sum_univ_two, cost, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  simp
  ring

theorem two_impossible {m : ℤ} (hm : Possible 2 (2*2^2) m) : 2^2 ≤ m := by
  by_contra! hl
  obtain ⟨a,c,e,f,hdet,_,rfl⟩ := necessary (by decide) hm hl
  unfold cost at hl
  have ha : a ≤ 3 := by
    by_contra! h
    nlinarith [sq_nonneg c, sq_nonneg e, sq_nonneg (f-2)]
  have hf : f ≤ 3 := by
    by_contra! h
    nlinarith [sq_nonneg c, sq_nonneg e, sq_nonneg (a-2)]
  have hsum : 6 ≤ a+f := by
    have h : 5 < a+f := by linarith [sq_nonneg (a-f), sq_nonneg (c+e)]
    omega
  rw [show a=3 by omega, show f=3 by omega] at hl hdet
  nlinarith [sq_nonneg (c-e)]

end ATG.SmallTwo
