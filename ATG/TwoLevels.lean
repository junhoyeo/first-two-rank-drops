module

public import ATG.RankModel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two levels of the kernel

When b < q, two sets of coordinates each detect every nonzero integral kernel
vector. A row with energy one can belong to at most one set. Thus a rank
deficit k costs at least 2k squared grid steps, even above unit error.
-/

namespace ATG

open Matrix Finset

variable {n : ℕ}

private theorem even_kernel_zero (G : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ v, G *ᵥ v = 0 → ∀ i, (2 : ℤ) ∣ v i) : G.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  suffices ∀ t : ℕ, ∀ u : Fin n → ℤ, (u i).natAbs = t → G *ᵥ u = 0 → u i = 0 from
    hi (this _ v rfl hk)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u hu hker
    by_contra hn
    choose w hw using h u hker
    have heq : u = (2 : ℤ) • w := funext hw
    rw [heq, Matrix.mulVec_smul, smul_eq_zero] at hker
    rw [hw i, Int.natAbs_mul] at hu
    have hlt : (w i).natAbs < t := by
      have : (u i).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp hn
      rw [hw i, Int.natAbs_mul] at this
      norm_num at this hu
      omega
    exact hn (by rw [hw i, ih _ hlt w rfl (hker.resolve_left (by decide)), mul_zero])

/-- If every integral kernel vector vanishing on s is even, then s has
at least as many coordinates as the real corank. Use the Gram matrix of
the original equations together with the coordinate restrictions. -/
private theorem detects_kernel (B : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) (k : ℕ)
    (hr : (B.map (fun z => (z : ℝ))).rank + k ≤ n)
    (h : ∀ v, B *ᵥ v = 0 → (∀ i ∈ s, v i = 0) → ∀ i, (2 : ℤ) ∣ v i) :
    k ≤ s.card := by
  let D := diagonal (fun i => if i ∈ s then (1 : ℤ) else 0)
  let G := Bᵀ * B + Dᵀ * D
  have hn : G.det ≠ 0 := by
    apply even_kernel_zero
    intro v hv
    have hz := congrArg (fun w => v ⬝ᵥ w) hv
    change v ⬝ᵥ (Bᵀ * B + Dᵀ * D) *ᵥ v = v ⬝ᵥ 0 at hz
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose,
      dotProduct_zero] at hz
    have hnn (x : Fin n → ℤ) : 0 ≤ x ⬝ᵥ x :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [add_eq_zero_iff_of_nonneg (hnn _) (hnn _), dotProduct_self_eq_zero,
      dotProduct_self_eq_zero] at hz
    apply h v hz.1
    intro i hi
    have he := congrFun hz.2 i
    simpa [D, Matrix.mulVec_diagonal, hi] using he
  let X := B.map (Int.castRingHom ℝ)
  let Y := D.map (Int.castRingHom ℝ)
  have hy : Y.rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    change i ∉ s at hi
    simp [Y, D, Matrix.row_apply, Matrix.diagonal_apply, hi]
  have hdet : (G.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change (G.map (fun z => (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hn
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin, show G = Bᵀ * B + Dᵀ * D from rfl,
    Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.transpose_map] at hfull
  have hadd (U V : Matrix (Fin n) (Fin n) ℝ) : (U + V).rank ≤ U.rank + V.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hle := (hadd (Xᵀ * X) (Yᵀ * Y)).trans
    (Nat.add_le_add (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_right _ _))
  change (Xᵀ * X + Yᵀ * Y).rank = n at hfull
  change X.rank + k ≤ n at hr
  omega

/-- A unit-energy row has a single entry, equal to 1 or -1. -/
private theorem unit_row_even (a v : Fin n → ℤ) (j : Fin n)
    (h : ∑ i, (a i)^2 = 1) (hj : a j ≠ 0) (he : 2 ∣ ∑ i, a i * v i) :
    2 ∣ v j := by
  rw [← Finset.add_sum_erase _ _ (mem_univ j)] at h he
  have hp : 0 < (a j)^2 := sq_pos_of_ne_zero hj
  have hn : 0 ≤ ∑ i ∈ univ.erase j, (a i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (a j)^2 = 1 := by omega
  have hz : ∑ i ∈ univ.erase j, (a i)^2 = 0 := by omega
  have hz' : ∑ i ∈ univ.erase j, a i * v i = 0 := Finset.sum_eq_zero fun i hi => by
    rw [(Finset.sum_sq_eq_zero_iff _ a).mp hz i hi, zero_mul]
  rw [hz', add_zero] at he
  have hh := dvd_mul_of_dvd_right he (a j)
  rwa [← mul_assoc, ← sq, hs, one_mul] at hh

private theorem kernel_row (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (hv : (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) *ᵥ v = 0)
    (i : Fin n) :
    d * v i + (∑ j, A i j * v j) + d*M*(K *ᵥ v) i = 0 := by
  rw [add_mulVec, add_mulVec, Matrix.smul_mulVec, one_mulVec, Matrix.smul_mulVec] at hv
  exact congrFun hv i

private theorem inactive_row (d M : ℤ) (A K : Matrix (Fin n) (Fin n) ℤ) (hd : d ≠ 0)
    (v : Fin n → ℤ) (hv : (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) *ᵥ v = 0)
    (i : Fin n) (hi : ∑ j, (A i j)^2 = 0) : M ∣ v i := by
  have hi' : ∑ j, A i j * v j = 0 := Finset.sum_eq_zero fun j hj => by
    rw [(Finset.sum_sq_eq_zero_iff _ (A i)).mp hi j hj, zero_mul]
  have h := kernel_row d M A K v hv i
  rw [hi', add_zero, mul_assoc, ← mul_add] at h
  refine ⟨-((K *ᵥ v) i), ?_⟩
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hd)

/-- Every positive wrap exponent forces at least k squared grid steps. -/
theorem one_level {n : ℕ} (b q k : ℕ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hs : (((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      ((2 : ℤ)^b * (2 : ℤ)^q) • K).map (fun z => (z : ℝ))).rank + k ≤ n)
    (hq : 0 < q) :
    (k : ℤ) ≤ ∑ i, ∑ j, (A i j)^2 := by
  let m := fun i => ∑ j, (A i j)^2
  let s := univ.filter fun i => m i ≠ 0
  have h₁ : k ≤ s.card := by
    apply detects_kernel _ s k hs
    intro v hv hzero i
    by_cases hi : m i = 0
    · exact (dvd_pow_self (2 : ℤ) hq.ne').trans
        (inactive_row _ _ A K (by positivity) v hv i hi)
    · rw [hzero i (mem_filter.mpr ⟨mem_univ _, hi⟩)]
      exact dvd_zero _
  apply le_trans (Int.ofNat_le.mpr h₁)
  unfold s
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  have h : 0 ≤ m i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (if m i ≠ 0 then (1 : ℤ) else 0) ≤ m i
  split <;> omega

/-- A rank loss of k costs at least 2k grid steps when q exceeds b.
There is no subunit error hypothesis. -/
theorem two_levels {n : ℕ} (b q k : ℕ) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hs : (((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      ((2 : ℤ)^b * (2 : ℤ)^q) • K).map (fun z => (z : ℝ))).rank + k ≤ n)
    (hb : 0 < b) (hq : b < q) :
    (2 : ℤ) * k ≤ ∑ i, ∑ j, (A i j)^2 := by
  classical
  let d := (2 : ℤ)^b
  let M := (2 : ℤ)^q
  let B := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K
  let m := fun i => ∑ j, (A i j)^2
  let target := fun j => ∃ i, m i = 1 ∧ A i j ≠ 0
  let s := univ.filter fun i => 0 < m i ∧ ¬target i
  let t := univ.filter fun i => 0 < m i ∧ (2 ≤ m i ∨ target i)
  have hd : d ≠ 0 := by unfold d; positivity
  have hd2 : (2 : ℤ) ∣ d := dvd_pow_self _ hb.ne'
  have hM2 : (2 : ℤ) ∣ M := dvd_pow_self _ (by omega)
  have hMd : d * 2 ∣ M := by
    unfold d M
    rw [← pow_succ]
    exact pow_dvd_pow _ hq
  have hm (i) : 0 ≤ m i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have row := kernel_row d M A K
  have silent := inactive_row d M A K hd
  have h₁ : k ≤ s.card := by
    apply detects_kernel B s k hs
    intro v hv hzero j
    by_cases hj : m j = 0
    · exact hM2.trans (silent v hv j hj)
    by_cases ht : target j
    · obtain ⟨i, hi, hij⟩ := ht
      apply unit_row_even (A i) v j hi hij
      have h := row v hv i
      have hz : (2 : ℤ) ∣ d * v i + (∑ l, A i l * v l) + d*M*(K *ᵥ v) i :=
        by rw [h]; exact dvd_zero _
      exact (dvd_add_right (dvd_mul_of_dvd_left hd2 _)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _)).mp hz)
    · rw [hzero j (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hm j) (Ne.symm hj), ht⟩)]
      exact dvd_zero _
  have h₂ : k ≤ t.card := by
    apply detects_kernel B t k hs
    intro v hv hzero i
    by_cases hi : m i = 0
    · exact hM2.trans (silent v hv i hi)
    have hp : 0 < m i := lt_of_le_of_ne (hm i) (Ne.symm hi)
    by_cases hheavy : 2 ≤ m i
    · rw [hzero i (mem_filter.mpr ⟨mem_univ _, hp, .inl hheavy⟩)]
      exact dvd_zero _
    have hm1 : m i = 1 := by omega
    have ha : M ∣ ∑ j, A i j * v j := by
      apply Finset.dvd_sum
      intro j _
      by_cases hij : A i j = 0
      · simp [hij]
      apply dvd_mul_of_dvd_right
      by_cases hj : m j = 0
      · exact silent v hv j hj
      have ht : target j := ⟨i, hm1, hij⟩
      rw [hzero j (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hm j) (Ne.symm hj), .inr ht⟩)]
      exact dvd_zero _
    have hz : M ∣ d * v i + (∑ j, A i j * v j) + d*M*(K *ᵥ v) i :=
      by rw [row v hv i]; exact dvd_zero _
    have hdiv : M ∣ d * v i := (dvd_add_left ha).mp
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left M d) _)).mp hz)
    exact (mul_dvd_mul_iff_left hd).mp (hMd.trans hdiv)
  have hsum : (s.card : ℤ) + t.card ≤ ∑ i, m i := by
    unfold s t
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := hm i
    by_cases hi : target i <;> simp [hi] <;> split_ifs <;> omega
  change (2 : ℤ) * k ≤ ∑ i, m i
  omega


/-- Real-valued error bound valid for any positive wrap exponent. -/
theorem one_level_bound {n : ℕ} (b q k : ℕ) (hq : 0 < q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    Real.sqrt (k : ℝ) / (2 : ℝ)^b ≤ error ((2 : ℤ)^q) Z K := by
  have hd : 0 < (2 : ℤ)^b := by positivity
  obtain ⟨A, h, he⟩ := model_rank _ ((2 : ℤ)^q) hd Z K hg
  rw [← he, Int.cast_pow, Int.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr
    (one_level b q k A K (by rwa [h]) hq)

/-- For q > b > 0 the error is at least √(2k) / 2ᵇ, without a cap. -/
theorem two_levels_bound {n : ℕ} (b q k : ℕ) (hb : 0 < b) (hq : b < q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    Real.sqrt (2 * (k : ℝ)) / (2 : ℝ)^b ≤ error ((2 : ℤ)^q) Z K := by
  have hd : 0 < (2 : ℤ)^b := by positivity
  obtain ⟨A, h, he⟩ := model_rank _ ((2 : ℤ)^q) hd Z K hg
  rw [← he, Int.cast_pow, Int.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    (Int.cast_le (R := ℝ)).mpr (two_levels b q k A K (by rwa [h]) hb hq)

/-- The quarter-grid, wrap-eight, corank-two example needs no case enumeration. -/
theorem six_lower (Z : Matrix (Fin 6) (Fin 6) ℝ) (K : Matrix (Fin 6) (Fin 6) ℤ)
    (hg : Grid 4 Z) (hr : Z.rank ≤ 4) :
    (1 : ℝ) / 2 ≤ error 8 Z K := by
  have h := two_levels_bound 2 3 2 (by decide) (by decide) Z K hg (by omega)
  have hs : Real.sqrt 4 = 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num [hs] at h ⊢
  exact h

end ATG
