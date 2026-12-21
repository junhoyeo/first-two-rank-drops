module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A two-row obstruction modulo eight

Eliminate the free frame coordinate from each column. An odd free
coefficient forces a combination of size at least four, while an even
pair must spend at least four squared steps apiece.
-/

namespace ATG.FrameExample

private theorem mod_four (r : ℤ) (h : (r : ZMod 8) = 4) : 16 ≤ r^2 := by
  have hzero : ((r - 4 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  norm_num at hd
  have hgap : r ≤ -4 ∨ 4 ≤ r := by omega
  rcases hgap with hgap | hgap <;> nlinarith

private theorem odd_combination (a c u w : ℤ) (x : ZMod 8)
    (h1 : (u : ZMod 8) + a * x = -4)
    (h2 : (w : ZMod 8) + c * x = 0) (hc : Odd c) :
    16 ≤ (a^2+c^2) * (u^2+w^2) := by
  have hmul : (-(4:ZMod 8)) * c = 4 := by
    obtain ⟨t,rfl⟩ := hc
    push_cast
    have he : (8 : ZMod 8) = 0 := by decide
    calc
      _ = 4 - 8*((t : ZMod 8)+1) := by ring
      _ = _ := by rw [he,zero_mul,sub_zero]
  have he : ((c*u-a*w:ℤ) : ZMod 8) = 4 := by
    push_cast
    calc
      _ = ((u:ZMod 8)+a*x)*c - ((w:ZMod 8)+c*x)*a := by ring
      _ = _ := by rw [h1,h2,zero_mul,sub_zero,hmul]
  have hgap := mod_four _ he
  linarith only [hgap, sq_nonneg (a*u+c*w)]

private theorem odd_cost (a c u w : ℤ) (x : ZMod 8)
    (h1 : (u : ZMod 8) + a * x = -4)
    (h2 : (w : ZMod 8) + c * x = 0) (hc : Odd c) :
    9 ≤ a^2+c^2+u^2+w^2 := by
  by_contra! h
  have hp := odd_combination a c u w x h1 h2 hc
  have hle : a^2+c^2 + (u^2+w^2) ≤ 8 := by omega
  have he : a^2+c^2 = 4 := by
    have hx := mul_le_mul_of_nonneg_left hle (add_nonneg (sq_nonneg a) (sq_nonneg c))
    nlinarith [sq_nonneg (a^2+c^2-4)]
  have hc' : c^2 ≤ 4 := by nlinarith [sq_nonneg a]
  have hsmall : -2 ≤ c ∧ c ≤ 2 := by constructor <;> nlinarith
  obtain ⟨t,ht⟩ := hc
  have ha : a^2=3 := by
    rcases (show c = -1 ∨ c = 1 by omega) with h | h <;> rw [h] at he <;> linarith
  have hsmall' : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  nlinarith

private theorem even_step (a u : ℤ) (x : ZMod 8)
    (h1 : (u : ZMod 8) + a*x = -4) (ha : Even a) :
    4 ≤ a^2+u^2 ∧ (a^2+u^2 = 4 → (a = -2 ∨ a = 2) ∧ u = 0) := by
  by_cases hz : a = 0
  · have h4 : ((-u:ℤ) : ZMod 8) = 4 := by
      simp only [hz,Int.cast_zero,zero_mul,add_zero] at h1
      rw [Int.cast_neg,h1,neg_neg]
    have := mod_four _ h4
    rw [neg_sq] at this
    subst a
    constructor <;> intros <;> omega
  obtain ⟨t,ht⟩ := ha
  have h4 : a ≤ -2 ∨ 2 ≤ a := by omega
  have hs : 4 ≤ a^2 := by rcases h4 with h | h <;> nlinarith
  constructor
  · nlinarith
  · intro he
    have hl : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
    exact ⟨by omega, by nlinarith⟩

theorem two_rows (a c u v w z : ℤ) (x y : ZMod 8)
    (hu : (u:ZMod 8)+a*x = -4) (hv : (v:ZMod 8)+a*y = 0)
    (hw : (w:ZMod 8)+c*x = 0) (hz : (z:ZMod 8)+c*y = -4) :
    9 ≤ u^2+v^2+a^2+(w^2+z^2+c^2) := by
  by_cases hc : Even c
  · by_cases ha : Even a
    · have h1 := even_step a u x hu ha
      have h2 := even_step c z y hz hc
      by_contra! ht
      have h1' : a^2+u^2 = 4 := by have := sq_nonneg v; have := sq_nonneg w; omega
      have h2' : c^2+z^2 = 4 := by have := sq_nonneg v; have := sq_nonneg w; omega
      have hw0 : w = 0 := by nlinarith
      obtain ⟨ha',rfl⟩ := h1.2 h1'
      obtain ⟨hc',_⟩ := h2.2 h2'
      rw [hw0, Int.cast_zero, zero_add] at hw
      rw [Int.cast_zero, zero_add] at hu
      have hx : (a:ZMod 8)*x = 0 := by
        rcases (show a = c ∨ a = -c by omega) with h | h
        · rwa [h]
        · rw [h, Int.cast_neg,neg_mul,hw,neg_zero]
      exact (by decide : (0:ZMod 8) ≠ -4) (hx.symm.trans hu)
    · have h := odd_cost c a z v y hz hv (Int.not_even_iff_odd.mp ha)
      linarith [sq_nonneg u,sq_nonneg w]
  · have h := odd_cost a c u w x hu hw (Int.not_even_iff_odd.mp hc)
    linarith [sq_nonneg v,sq_nonneg z]

end ATG.FrameExample

