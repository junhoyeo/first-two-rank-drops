module

public import ATG.Model
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Modular reconstruction for the trace and skew difference in dimension two. -/

namespace ATG.SmallTwo

/-- The trace and nonnegative skew difference pass the arithmetic tests. -/
def Pass (d T h : ℤ) : Prop :=
  0 ≤ h ∧ ¬ 8 ∣ T^2 + h^2 ∧ ∃ x y : ℤ, x^2 + y^2 = T^2 + h^2 - 8*d^2

/-- Squared cost of an integral decoded matrix. -/
def cost (d a c e f : ℤ) : ℤ :=
  (a-d)^2 + c^2 + e^2 + (f-d)^2

def objective (d T h : ℤ) : ℤ := (T-d)^2 + h^2 - 3*d^2

/-- For a 2-by-2 matrix an odd cofactor is equivalent to an odd entry. -/
def Primitive (a c e f : ℤ) : Prop := ¬ (2 ∣ a ∧ 2 ∣ c ∧ 2 ∣ e ∧ 2 ∣ f)

private theorem square_cases (x : ℤ) :
    (x % 4 = 0 ∧ x^2 % 8 = 0) ∨ (x % 4 = 2 ∧ x^2 % 8 = 4) ∨
      (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x % 4)^2 % 8 := by
    change x^2 ≡ (x % 4)^2 [ZMOD 8]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2*(x/4)^2 - x*(x/4), ?_⟩
    nth_rw 1 [show x % 4 = x - 4*(x/4) by omega]
    ring
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega)
    with hx | hx | hx | hx <;> rw [hx] at h <;> norm_num at h <;> omega

private theorem four_squares {a c e f : ℤ} (h : 8 ∣ a^2+c^2+e^2+f^2) :
    2 ∣ a ∧ 2 ∣ c ∧ 2 ∣ e ∧ 2 ∣ f := by
  have ha := square_cases a
  have hc := square_cases c
  have he := square_cases e
  have hf := square_cases f
  omega

theorem encode {d a c e f : ℤ} (hd : 2 ∣ d)
    (hdet : a*f - c*e = 2*d^2) (ho : Primitive a c e f) :
    Pass d (a+f) |c-e| ∧ cost d a c e f = objective d (a+f) |c-e| := by
  have heq := sq_abs (c-e)
  refine ⟨⟨abs_nonneg _, ?_, a-f, c+e, ?_⟩, ?_⟩
  · intro bad
    apply ho
    apply four_squares
    obtain ⟨z, hz⟩ := bad
    obtain ⟨u, hu⟩ := hd
    refine ⟨z-2*u^2, ?_⟩
    rw [hu] at hdet
    linarith
  · linarith
  · unfold cost objective
    linarith

/-- An ordering of the representing pair can be chosen with matching
parities, but without forcing all four half-sums to be even. -/
private theorem order_pair {d T h x y : ℤ} (ho : ¬8 ∣ T^2+h^2)
    (hs : x^2+y^2 = T^2+h^2-8*d^2) :
    ∃ u v : ℤ, u^2+v^2 = T^2+h^2-8*d^2 ∧
      2 ∣ T+u ∧ 2 ∣ v+h ∧
      ¬(4 ∣ T+u ∧ 4 ∣ v+h ∧ 4 ∣ v-h ∧ 4 ∣ T-u) := by
  have ha := square_cases T
  have hb := square_cases h
  have hc := square_cases x
  have he := square_cases y
  by_cases p : 2 ∣ T+x ∧ 2 ∣ y+h ∧ ¬(4 ∣ T+x ∧ 4 ∣ y+h ∧ 4 ∣ y-h ∧ 4 ∣ T-x)
  · exact ⟨x, y, hs, p.1, p.2.1, p.2.2⟩
  · refine ⟨y, x, (add_comm _ _).trans hs, ?_⟩
    omega

theorem decode {d T h : ℤ} (hp : Pass d T h) :
    ∃ a c e f : ℤ, a*f - c*e = 2*d^2 ∧ Primitive a c e f ∧
      cost d a c e f = objective d T h := by
  obtain ⟨_, ho, x, y, hs⟩ := hp
  obtain ⟨u, v, huv, ha, hc, hodd⟩ := order_pair ho hs
  obtain ⟨a, ea⟩ := ha
  obtain ⟨c, ec⟩ := hc
  obtain ⟨e, ee⟩ : 2 ∣ v-h := by omega
  obtain ⟨f, ef⟩ : 2 ∣ T-u := by omega
  refine ⟨a, c, e, f, ?_, ?_, ?_⟩
  · rw [show u = a-f by omega, show v = c+e by omega,
      show T = a+f by omega, show h = c-e by omega] at huv
    linarith
  · unfold Primitive
    omega
  · rw [show u = a-f by omega, show v = c+e by omega,
      show T = a+f by omega, show h = c-e by omega] at huv
    unfold cost objective
    rw [show T = a+f by omega, show h = c-e by omega]
    linarith

end ATG.SmallTwo
