module

public import ATG.SmallTwo.Parity

@[expose] public section

/-! A short search window from rounding a root of a quadratic with fixed trace. -/

namespace ATG.SmallTwo

/-- The exact window of trace and skew values used by the two-square sieve. -/
def Window (d T h : ℤ) : Prop :=
  |(T : ℝ) - 2*Real.sqrt 2*d| < 4 ∧ h^2 < 20*d

noncomputable def cutoff (d : ℝ) : ℝ :=
  (2*Real.sqrt 2*d-d)^2 - 3*d^2 + 7*d

private theorem sqrt_bounds : 7/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 17/12 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem center {d : ℝ} (hd : 0 < d) :
    let p := 2*Real.sqrt 2*d
    p^2 = 8*d^2 ∧ 14*d/5 < p ∧ p < 17*d/6 := by
  dsimp
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨l,u⟩ := sqrt_bounds
  refine ⟨?_, ?_, ?_⟩
  · linarith [congrArg (fun x : ℝ => x*d^2) h]
  · linarith [mul_lt_mul_of_pos_right l hd]
  · linarith [mul_lt_mul_of_pos_right u hd]

theorem short_window {d T h : ℤ} (hd : 0 < d) (hp : Pass d T h)
    (hm : (objective d T h : ℝ) < cutoff d) : Window d T h := by
  obtain ⟨_, _, x, y, hs⟩ := hp
  have hsum : 8*d^2 ≤ T^2+h^2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hsum' : 8*(d:ℝ)^2 ≤ (T:ℝ)^2+(h:ℝ)^2 := by exact_mod_cast hsum
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hsq, hl, hu⟩ := center hd'
  unfold objective cutoff at hm
  push_cast at hm
  set p := 2 * Real.sqrt 2 * (d:ℝ)
  have hlow : p - 7/2 < (T:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hd'.le
    linarith [sq_nonneg (h:ℝ)]
  have hhigh : (T:ℝ) < p + 4 := by
    by_contra! ht
    have hv : (T:ℝ) - d ≥ p + 4 - d := by linarith
    nlinarith [sq_nonneg (h:ℝ)]
  have hh : (h:ℝ)^2 < 20*(d:ℝ) := by
    have hz : 0 ≤ (p-d)*((T:ℝ)-p+7/2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [sq_nonneg ((T:ℝ)-p)]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by exact_mod_cast hh⟩

private theorem root_round {D t : ℝ} (hd : 16 ≤ D)
    (hlo : 8*D^2 ≤ t^2) (hhi : t^2 - 8*D^2 ≤ 6*D) :
    ∃ a : ℤ, (1 - ((a:ℝ) * (t - a) - 2*D^2))^2 < 3*D := by
  let s := Real.sqrt (t^2 - 8*D^2)
  have hs : s^2 = t^2-8*D^2 := Real.sq_sqrt (sub_nonneg.mpr hlo)
  have hsp : 0 ≤ s := Real.sqrt_nonneg _
  let a := ⌊(t+s+1)/2⌋
  let u := 2*(a:ℝ)-t-s
  have hu : -1 ≤ u ∧ u ≤ 1 := by
    have h₁ : (a:ℝ) ≤ (t+s+1)/2 := Int.floor_le _
    have h₂ : (t+s+1)/2 < (a:ℝ)+1 := Int.lt_floor_add_one _
    dsimp [u]
    constructor <;> linarith
  have he : 1 - ((a:ℝ) * (t - a) - 2*D^2) = 1 + s*u/2 + u^2/4 := by
    dsimp [u]
    linarith
  have hl : -(5/4+s/2) ≤ 1+s*u/2+u^2/4 := by
    nlinarith [mul_nonneg hsp (show 0 ≤ u+1 by linarith [hu.1])]
  have hh : 1+s*u/2+u^2/4 ≤ 5/4+s/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hsp, hu.1, hu.2]
  have hsq : (5/4+s/2)^2 < 3*D := by
    linarith [sq_nonneg (s - 5)]
  refine ⟨a, ?_⟩
  rw [he]
  exact lt_of_le_of_lt (sq_le_sq' hl hh) hsq

theorem large_witness {d : ℤ} (hd : 16 ≤ d) :
    ∃ a c e f : ℤ, a*f - c*e = 2*d^2 ∧ Primitive a c e f ∧
      (cost d a c e f : ℝ) < cutoff d ∧ cost d a c e f < d^2 := by
  have hd' : 16 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hsq, hl, hu⟩ := center (show 0 < (d:ℝ) by linarith)
  set p := 2 * Real.sqrt 2 * (d:ℝ)
  let T := ⌈p⌉
  have hlo : p ≤ (T:ℝ) := Int.le_ceil p
  have hhi : (T:ℝ) < p+1 := Int.ceil_lt_add_one p
  have tlo : 8*(d:ℝ)^2 ≤ (T:ℝ)^2 := by nlinarith
  have thi : (T:ℝ)^2 - 8*(d:ℝ)^2 ≤ 6*d := by nlinarith
  obtain ⟨a, ha⟩ := root_round hd' tlo thi
  let z := a*(T-a)-2*d^2
  have he : cost d a 1 z (T-a) = (T-d)^2+(1-z)^2-3*d^2 := by
    unfold cost z
    ring
  have hc : (cost d a 1 z (T-a) : ℝ) < cutoff d := by
    rw [he]
    unfold z cutoff
    push_cast
    change _ < (p-d)^2-3*(d:ℝ)^2+7*d
    have hbase : ((T:ℝ)-d)^2 ≤ (p+1-d)^2 := by nlinarith
    linarith
  have hc' : cutoff d < (d:ℝ)^2 := by
    change (p-d)^2-3*(d:ℝ)^2+7*d < _
    nlinarith [mul_lt_mul_of_pos_right hl (show 0 < (d:ℝ) by linarith)]
  refine ⟨a, 1, z, T-a, by unfold z; ring, ?_, hc, ?_⟩
  · unfold Primitive
    omega
  · exact_mod_cast hc.trans hc'

end ATG.SmallTwo
