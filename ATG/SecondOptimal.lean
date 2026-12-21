module

public import ATG.Second
public import ATG.PathRigidity
public import ATG.Delete

@[expose] public section

/-!
# The second loss of rank (Theorem 10)

The estimate holds for every feasible real matrix and its given wrap.
We characterize attainment in every dimension and describe the complete
decoded residual, with signs, below the price of two diagonal deletions.
-/

namespace ATG

open Matrix

variable {n : ℕ}

private theorem second_energy (b q : ℕ) (hb : 0 < b)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hr : (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
      ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + 2 ≤ n) :
    let t := (q+b-1)/b
    let d₂ := (2^b)^2
    (2:ℤ) * ↑(min t d₂ : ℕ) ≤ (∑ i,∑ j,(A i j)^2) ∧
      (t < d₂ → (∑ i,∑ j,(A i j)^2) = (2:ℤ)*t → SignedPaths A 2 t) := by
  intro t d₂
  let B := (2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A
  by_cases hn : B.det = 0
  · have hc := smithCount_bound (b+q) B K
    rw [Fintype.card_fin,pow_add] at hc
    have hcnt : 2 ≤ smithCount (b+q) B := Nat.le_of_add_le_add_left (hr.trans hc)
    have hd : (d₂ : ℤ) = ((2 : ℤ)^b)^2 := by simp [d₂]
    by_cases hm : (∑ i, ∑ j, (A i j)^2) < 2*((2:ℤ)^b)^2
    · have hs := Second.singular_strict b q hb A hm hn hcnt
      change (↑(2 * min t d₂ : ℕ) : ℤ) < _ at hs
      rw [Nat.cast_mul,Nat.cast_ofNat] at hs
      refine ⟨hs.le,fun ht h => ?_⟩
      rw [min_eq_left ht.le] at hs
      exact (hs.ne h.symm).elim
    rw [← hd] at hm
    constructor
    · exact le_trans (Int.mul_le_mul_of_nonneg_left
        (Int.ofNat_le.mpr (min_le_right _ _)) (by decide)) (le_of_not_gt hm)
    · intro ht h
      omega
  obtain ⟨h,he⟩ := path_rigidity b q 2 t hb (Second.ceil_lt b q hb) A K hn hr
  norm_num at h he
  exact ⟨(Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (min_le_left _ _))
    (by decide : (0:ℤ) ≤ 2)).trans h, fun _ => he⟩

private theorem second_residual (b q : ℕ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + 2 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, (2:ℝ)^b * Z i j =
        (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ)) ∧
      (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
        ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + 2 ≤ n ∧
      error ((2:ℤ)^q) Z K = Real.sqrt (↑(∑ i, ∑ j, (A i j)^2) : ℝ) / (2:ℝ)^b := by
  let d := (2:ℤ)^b
  let M := (2:ℤ)^q
  let W := Matrix.of fun i j => Classical.choose (hg i j)
  let A := W - (d*M) • K - d • (1 : Matrix (Fin n) (Fin n) ℤ)
  have h (i j) : (d:ℝ) * Z i j =
      ((d • (1:Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ) := by
    simp only [A, add_sub_cancel, sub_add_cancel]
    exact Classical.choose_spec (hg i j)
  have hd : 0 < d := by unfold d; positivity
  have hm : (d:ℝ) • Z = (d • (1:Matrix (Fin n) (Fin n) ℤ) + A +
    (d*M) • K).map (fun z => (z:ℝ)) := Matrix.ext h
  refine ⟨A,?_,?_,?_⟩
  · simpa only [d,M,Int.cast_pow,Int.cast_ofNat] using h
  · rw [← hm, Matrix.rank_smul_of_mem_nonZeroDivisors Z
      (mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hd.ne'))]
    exact hr
  · simpa only [d,M,Int.cast_pow,Int.cast_ofNat] using scaled_error hd Z A K h

/-- Every feasible pair of corank at least two has error at least
the cheaper of two disjoint paths and two diagonal deletions. -/
theorem second_rank_bound (b q : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + 2 ≤ n) :
    Real.sqrt (2 * (↑(min ((q+b-1)/b) ((2^b)^2) : ℕ) : ℝ)) / (2:ℝ)^b ≤
      error ((2:ℤ)^q) Z K := by
  obtain ⟨A,_,ha,he⟩ := second_residual b q Z K hg hr
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
    (Int.cast_le (R := ℝ)).mpr (second_energy b q hb A K ha).1

/-- Below the deletion threshold, the entire residual of a feasible pair
attaining the bound is a family of two disjoint signed paths, and conversely. -/
theorem second_rank_paths_iff (b q : ℕ) (hb : 0 < b) (ht : (q+b-1)/b < (2^b)^2)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + 2 ≤ n) :
    error ((2:ℤ)^q) Z K = Real.sqrt (2 * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A 2 ((q+b-1)/b) ∧
        ∀ i j, (2:ℝ)^b * Z i j =
          (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ) := by
  constructor
  · intro he
    obtain ⟨A,h,ha,he'⟩ := second_residual b q Z K hg hr
    have hs := (div_left_inj' (by positivity : (2:ℝ)^b ≠ 0)).mp (he'.symm.trans he)
    have hs' := congrArg (fun x : ℝ => x^2) hs
    have hnon : (0:ℝ) ≤ ↑(∑ i,∑ j,(A i j)^2) :=
      by push_cast; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hnon, Real.sq_sqrt (by positivity)] at hs'
    refine ⟨A,(second_energy b q hb A K ha).2 ht ?_,h⟩
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hs'
  · rintro ⟨A,hA,h⟩
    have he := scaled_error (d := (2:ℤ)^b) (M := (2:ℤ)^q)
      (by positivity) Z A K (by simpa only [Int.cast_pow,Int.cast_ofNat] using h)
    simpa only [hA.energy, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat, Int.cast_pow,
      Int.cast_ofNat] using he



/-- Theorem 10: the stated lower bound is the least attainable absolute
error precisely when the two paths fit or two diagonal deletions are cheaper. -/
theorem second_rank_drop (b q : ℕ) (hb : 0 < b) (hq : 0 < q) (hn : 2 ≤ n) :
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank + 2 ≤ n ∧ error ((2:ℤ)^q) Z K = e}
      (Real.sqrt (2 * (↑(min ((q+b-1)/b) ((2^b)^2) : ℕ) : ℝ)) / (2:ℝ)^b) ↔
      2*(((q+b-1)/b)+1) ≤ n ∨ (2^b)^2 ≤ (q+b-1)/b := by
  let t := (q+b-1)/b
  have hqt : q ≤ b*t := by
    have hh := Nat.mod_add_div (q+b-1) b
    have hr := Nat.mod_lt (q+b-1) hb
    unfold t
    omega
  constructor
  · intro h
    by_cases ht : (2^b)^2 ≤ t
    · exact Or.inr ht
    obtain ⟨Z,K,hg,hr,he⟩ := h.1
    rw [min_eq_left (le_of_not_ge ht)] at he
    obtain ⟨_,hp,_⟩ := (second_rank_paths_iff _ _ hb (lt_of_not_ge ht) Z K hg hr).mp he
    exact Or.inl hp.dimension
  · intro h
    constructor
    · by_cases ht : (2^b)^2 ≤ t
      · rw [min_eq_right ht]
        obtain ⟨Z,K,hg,hr,he⟩ := delete_upper b q hn
        refine ⟨Z,K,hg,hr,?_⟩
        rw [he,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity),mul_div_cancel_right₀ _ (by positivity)]
      · have hfit : 2*(t+1) ≤ n := h.resolve_right ht
        rw [min_eq_left (le_of_not_ge ht)]
        simpa only [Set.mem_ofPred_eq,Nat.cast_ofNat] using paths_upper b q hqt hfit
    · rintro _ ⟨Z,K,hg,hr,rfl⟩
      exact second_rank_bound b q hb Z K hg hr

end ATG
