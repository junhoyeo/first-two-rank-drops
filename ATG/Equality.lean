module

public import ATG.PathRigidity
public import ATG.Endpoint
public import ATG.GridCost
public import ATG.SmallBound
public import ATG.Threshold

@[expose] public section

/-!
# Equality in both general bounds (Theorem C)

We separate the unit-error endpoint from the nonsingular case. The former
can lose only one rank after lifting, while the latter forces disjoint
signed paths. The public criteria below use the original real error set.
-/

namespace ATG

open Support
variable {n : ℕ}

/-- Real absolute errors of admissible pairs in (1). -/
def errors (n b q k : ℕ) : Set ℝ :=
  {e | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
    Grid ((2:ℤ)^b) Z ∧ Z.rank + k ≤ n ∧ error ((2:ℤ)^q) Z K = e}

private theorem ceiling_spec {b q : ℕ} (hb : 0 < b) :
    q ≤ b*((q+b-1)/b) ∧ b*((q+b-1)/b) < b+q := by
  have hh := Nat.mod_add_div (q+b-1) b
  have hr := Nat.mod_lt (q+b-1) hb
  omega

/-- Below unit error the integer shift is nonsingular. At unit error
this still holds if the raw rank deficit is at least two. -/
theorem regular_at_endpoint (b q k : ℕ) (hq : 0 < q)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hr : (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
      ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + k ≤ n)
    (hle : cost A ≤ ((2:ℕ)^b)^2)
    (hstrict : cost A < ((2:ℕ)^b)^2 ∨ 2 ≤ k) :
    ((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0 := by
  rcases hle.eq_or_lt with he | ht
  · intro hzero
    have hM : 2 ≤ (2:ℤ)^q := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hq
    have h := (endpoint _ _ A K (by positivity : (2:ℤ)^b ≠ 0) hM
      (by rw [← cast_cost, he]; push_cast; rfl) hzero).2.2
    omega
  · apply det_ne_of_small
    rw [← cast_cost]
    exact_mod_cast ht

/-- Exact integer form of the stronger capped lower bound. -/
theorem path_bound_grid (b q k : ℕ) (hb : 0 < b)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hr : (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
      ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + k ≤ n) :
    min ((2^b)^2) (k*((q+b-1)/b)) ≤ cost A := by
  by_cases h : cost A < ((2:ℕ)^b)^2
  · have hdet := det_ne_of_small ((2:ℤ)^b) A (by rw [← cast_cost]; exact_mod_cast h)
    have hp := (path_rigidity b q k _ hb (ceiling_spec hb).2 A K hdet hr).1
    rw [← cast_cost] at hp
    exact (min_le_right _ _).trans (by exact_mod_cast hp)
  exact (min_le_left _ _).trans (le_of_not_gt h)

/-- Theorem C, lower bound, including singular corrected matrices. -/
theorem path_bound (b q k : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    min 1 (Real.sqrt ((k:ℝ) * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b) ≤
      error ((2:ℤ)^q) Z K := by
  obtain ⟨A,ha,he⟩ := model_rank _ ((2:ℤ)^q) (by positivity : 0 < (2:ℤ)^b) Z K hg
  have hc := path_bound_grid b q k hb A K (by rwa [ha])
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [← he, ← cast_cost, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have hp : 0 < (2:ℝ)^b := by positivity
  have h := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc') hp.le
  rw [Nat.cast_min, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
    Real.sqrt_monotone.map_min, Real.sqrt_sq hp.le, ← min_div_div_right hp.le,
    div_self hp.ne'] at h
  exact h

private theorem cost_normalize (b m : ℕ) :
    Real.sqrt (↑(min ((2^b)^2) m : ℕ) : ℝ) / (2:ℝ)^b =
      min 1 (Real.sqrt m / (2:ℝ)^b) := by
  have hp : 0 < (2:ℝ)^b := by positivity
  rw [Nat.cast_min, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_monotone.map_min, Real.sqrt_sq hp.le, ← min_div_div_right hp.le,
    div_self hp.ne']

private theorem capped_witness (b q k m : ℕ) (hb : 0 < b) (hq : 0 < q)
    (hkm : m ≤ k*((q+b-1)/b))
    (h : IsLeast (errors n b q k) (min 1 (Real.sqrt (m:ℝ) / (2:ℝ)^b)))
    (hsmall : m < ((2:ℕ)^b)^2 ∨ 2 ≤ k) :
    m = k*((q+b-1)/b) ∧ m ≤ (2^b)^2 ∧ k*(((q+b-1)/b)+1) ≤ n := by
  rw [← cost_normalize] at h
  obtain ⟨A, hA, hc⟩ := ((grid_cost_least (n:=n) b q k _).mpr h).1
  obtain ⟨K,hK⟩ := (smith_iff _ _ _).mpr hA
  rw [pow_add, Fintype.card_fin] at hK
  have hn := regular_at_endpoint b q k hq A K hK (by omega) (by omega)
  obtain ⟨hbound,hrig⟩ := path_rigidity b q k _ hb (ceiling_spec hb).2 A K hn hK
  rw [← cast_cost] at hbound hrig
  have hh : k*((q+b-1)/b) ≤ cost A := by exact_mod_cast hbound
  have he : cost A = k*((q+b-1)/b) := by omega
  exact ⟨by omega,by omega,(hrig (by exact_mod_cast he)).dimension⟩

/-- Theorem C at k = 1: when the threshold is below one, the
dimension hypothesis of Theorem A is necessary as well as sufficient. -/
theorem first_rank_drop_iff (b q : ℕ) (hb : 0 < b) (hq : 0 < q) (hn : 0 < n) :
    IsLeast (errors n b q 1) (min 1 (Real.sqrt (↑((q+b-1)/b : ℕ) : ℝ) / (2:ℝ)^b)) ↔
      (2^b)^2 ≤ (q+b-1)/b ∨ (q+b-1)/b + 1 ≤ n := by
  let t := (q+b-1)/b
  constructor
  · intro h
    by_cases ht : (2^b)^2 ≤ t
    · exact Or.inl ht
    · have hw := capped_witness (n:=n) b q 1 t hb hq (by rw [one_mul]) h
        (Or.inl (lt_of_not_ge ht))
      exact Or.inr (by simpa only [one_mul] using hw.2.2)
  · rintro (h | h)
    · have he := cost_normalize b t
      rw [min_eq_left h, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_sq (by positivity), div_self (by positivity)] at he
      refine ⟨?_, ?_⟩
      · rw [← he]
        exact small_delete b q hn
      · rintro _ ⟨Z,K,hg,hr,rfl⟩
        simpa only [Nat.cast_one, one_mul] using path_bound b q 1 hb Z K hg hr
    · exact first_rank_drop b q hb hq h

/-- For k ≥ 2 the capped path bound is attained exactly when there
is room for the paths and their squared cost is at most one. -/
theorem path_equality_iff (b q k : ℕ) (hb : 0 < b) (hq : 0 < q) (hk : 2 ≤ k) :
    IsLeast (errors n b q k)
      (min 1 (Real.sqrt ((k:ℝ) * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b)) ↔
      k*((q+b-1)/b) ≤ (2^b)^2 ∧ k*(((q+b-1)/b)+1) ≤ n := by
  let t := (q+b-1)/b
  constructor
  · intro h
    have he : IsLeast (errors n b q k) (min 1 (Real.sqrt (↑(k*t:ℕ) : ℝ) / (2:ℝ)^b)) := by
      rw [Nat.cast_mul]
      exact h
    exact (capped_witness b q k (k*t) hb hq le_rfl he (Or.inr hk)).2
  · rintro ⟨hc,hfit⟩
    constructor
    · have he := cost_normalize b (k*t)
      rw [min_eq_right hc, Nat.cast_mul] at he
      rw [← he]
      exact paths_upper b q (ceiling_spec hb).1 hfit
    · rintro _ ⟨Z,K,hg,hr,rfl⟩
      exact path_bound b q k hb Z K hg hr

/-- Equality criterion for the original rounded determinant bound
(Theorem B). The separate ceiling of each path cannot be omitted. -/
theorem determinant_equality_iff (b q k : ℕ) (hb : 0 < b) (hq : 0 < q) (hk : 2 ≤ k) :
    IsLeast (errors n b q k)
      (min 1 (Real.sqrt (↑((q*k+b-1)/b : ℕ) : ℝ) / (2:ℝ)^b)) ↔
      (q*k+b-1)/b = k*((q+b-1)/b) ∧
      k*((q+b-1)/b) ≤ (2^b)^2 ∧ k*(((q+b-1)/b)+1) ≤ n := by
  have hkm : (q*k+b-1)/b ≤ k*((q+b-1)/b) := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    have h : q*k ≤ k*((q+b-1)/b)*b := by
      refine (Nat.mul_le_mul_right k ((ceiling_spec (q:=q) hb).1)).trans_eq ?_
      ac_rfl
    omega
  constructor
  · intro h
    have hw := capped_witness b q k _ hb hq hkm h (Or.inr hk)
    exact ⟨hw.1,hw.1 ▸ hw.2.1,hw.2.2⟩
  · rintro ⟨he,h⟩
    rw [he,Nat.cast_mul]
    exact (path_equality_iff b q k hb hq hk).mpr h

end ATG
