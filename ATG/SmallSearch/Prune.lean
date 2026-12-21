module

public import ATG.SmallSearch.Grid

@[expose] public section

/-! The determinant multiplier and the ball centered at the corresponding
positive scalar matrix both follow from the same AM–GM remainder. -/

namespace ATG.SmallSearch
open Matrix Finset Support

variable {s : ℕ}

def shifted (b : ℕ) (A : Matrix (Fin s) (Fin s) ℤ) :=
  (2:ℤ)^b • (1 : Matrix (Fin s) (Fin s) ℤ) + A

noncomputable def multiplier (b q s j : ℕ) : ℝ :=
  (j:ℝ) * (2:ℝ)^(q-b*(s-1))

noncomputable def center (b q s j : ℕ) : ℝ :=
  (multiplier b q s j)^((s:ℝ)⁻¹)

def pruned (b q j : ℕ) (A : Matrix (Fin s) (Fin s) ℤ) : Prop :=
  multiplier b q s j < (1 + 1 / Real.sqrt s)^s ∧
  let β := center b q s j
  let d := (2:ℝ)^b
  (∑ i, ∑ l, ((shifted b A i l : ℝ) - β*d*(1 : Matrix (Fin s) (Fin s) ℝ) i l)^2)
    < β*d^2*(1 - (s:ℝ)*(β-1)^2)

theorem prune (b q j : ℕ) (hs : 0 < s) (hq : b*s ≤ b+q)
    (hj : 0 < j) (A : Matrix (Fin s) (Fin s) ℤ) (hm : cost A < ((2:ℕ)^b)^2)
    (hdet : (shifted b A).det = (j:ℤ)*2^(b+q)) : pruned b q j A := by
  let β := center b q s j
  let d := (2:ℝ)^b
  let I := (1 : Matrix (Fin s) (Fin s) ℝ)
  let C := (shifted b A).map (fun z => (z:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hs' : 0 < (s:ℝ) := by positivity
  have hm1 : 1 ≤ multiplier b q s j := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj) (one_le_pow₀ (by norm_num))
  have hb : 1 ≤ β := Real.one_le_rpow hm1 (by positivity)
  have hb' : 0 < β := by linarith
  have hp : β^s = multiplier b q s j :=
    Real.rpow_inv_natCast_pow (by linarith) hs.ne'
  have hde : (β*d)^s ≤ |C.det| := by
    have hsx : b*(s-1) + b = b*s := by
      rw [← Nat.mul_succ, show (s-1).succ = s by omega]
    have hexp : q-b*(s-1)+b*s = b+q := by omega
    have hh : (β*d)^s = C.det := by
      unfold C
      rw [← Int.cast_det, hdet, mul_pow, hp]
      unfold d multiplier
      rw [← pow_mul, mul_assoc, ← pow_add, hexp]
      push_cast
      rfl
    exact hh.trans_le (le_abs_self _)
  have hcost : (∑ i, ∑ l, (C i l - d * I i l)^2) = (cost A:ℝ) := by
    have hentry (i l : Fin s) : C i l - d * I i l = (A i l:ℝ) := by
      simp only [C, shifted, d, I, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Matrix.one_apply,
        Int.cast_ite, Int.cast_one, Int.cast_zero, add_sub_cancel_left]
    simp only [hentry]
    exact_mod_cast (cast_cost A).symm
  have he := centered_bound C d β hd hb hde
  rw [hcost] at he
  let L := ∑ i, ∑ l, (C i l - β*d*I i l)^2
  have hsmall : (cost A:ℝ) < d^2 := by unfold d; exact_mod_cast hm
  have hL : L < β*d^2*(1 - (s:ℝ)*(β-1)^2) := by
    unfold L I
    linarith only [he, mul_lt_mul_of_pos_left hsmall hb']
  refine ⟨?_,hL⟩
  have hL0 : 0 ≤ L := by unfold L; positivity
  have hcut : 0 < 1 - (s:ℝ)*(β-1)^2 :=
    pos_of_mul_pos_right (hL0.trans_lt hL) (by positivity)
  have hroot : 0 < Real.sqrt s := by positivity
  have hlt : β < 1 + 1 / Real.sqrt s := by
    rw [add_comm, ← sub_lt_iff_lt_add, lt_div_iff₀ hroot]
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow, Real.sq_sqrt hs'.le]
    linarith
  rw [← hp]
  exact pow_lt_pow_left₀ hlt hb'.le hs.ne'

theorem size_two (b q j : ℕ) (hs : 0 < s) (hq : 0 < q) (hj : 0 < j)
    (A : Matrix (Fin s) (Fin s) ℤ) (hp : pruned b q j A) : 2 ≤ s := by
  by_contra! h
  have he : s = 1 := by omega
  subst s
  have h1 := hp.1
  simp only [multiplier, Nat.sub_self, mul_zero, Nat.sub_zero, Nat.cast_one,
    Real.sqrt_one, div_one, pow_one, one_add_one_eq_two] at h1
  have hpow : (2:ℝ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ q from hq)
  exact h1.not_ge (hpow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj)))

end ATG.SmallSearch

