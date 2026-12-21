module

public import ATG.Support.Bound

@[expose] public section

/-!
At the least possible connected cost, the incidence kernel is zero.
The unique matching of a nonzero minor contributes a power of d.
-/

open Matrix Finset Equiv
namespace ATG.Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Matrix ι ι ℤ}

lemma tree_cost (hc : Connected A) (hv : cost A < Fintype.card ι) :
    cost A + 1 = Fintype.card ι ∧ (∑ j, excess A j) = 0 ∧
    Module.finrank (ZMod 2) (LinearMap.ker (incidence A).mulVecLin) = 0 := by
  have := kernel_bound hc
  have := cost_eq A
  omega

lemma tree_entries (hc : Connected A) (hv : cost A < Fintype.card ι) (i j : ι) :
    (i = j → A i j = 0) ∧ (A i j ≠ 0 → |A i j| = 1) := by
  have hs := (tree_cost hc hv).2.1
  have h₁ := single_le_sum (f := excess A) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [hs] at h₁
  have h₂ := single_le_sum (s := univ)
    (f := fun x => (A x j).natAbs ^ 2 - weight A x j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change _ ≤ excess A j at h₂
  have h₃ : (A i j).natAbs ≤ (A i j).natAbs ^ 2 := by nlinarith
  have ha := Int.natCast_natAbs (A i j)
  constructor
  · rintro rfl
    simp [weight] at h₂
    omega
  · intro hn
    have hw : weight A i j ≤ 1 := by unfold weight; split <;> omega
    omega

lemma tree_terms (hc : Connected A) (hv : cost A < Fintype.card ι)
    (d : ℤ) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ ↪ ι) :
    (terms ((d • (1 : Matrix ι ι ℤ) + A).submatrix r c)).card ≤ 1 := by
  simpa only [(tree_cost hc hv).2.2, pow_zero] using terms_bound d A r c

lemma tree_det (hc : Connected A) (hv : cost A < Fintype.card ι)
    (d : ℤ) (hd : 2 ≤ d) :
    |(d • (1 : Matrix ι ι ℤ) + A).det| = d ^ Fintype.card ι := by
  let B := d • (1 : Matrix ι ι ℤ) + A
  have h1 : (terms B).card ≤ 1 :=
    tree_terms hc hv d (Function.Embedding.refl ι) (Function.Embedding.refl ι)
  have hdiag (i : ι) : B i i = d := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, (tree_entries hc hv i i).1 rfl, add_zero]
  have hmem : (1 : Perm ι) ∈ terms B :=
    mem_filter.mpr ⟨mem_univ _,fun i => by rw [Perm.one_apply,hdiag]; omega⟩
  have hsingle : terms B = {1} := eq_singleton_iff_unique_mem.mpr
    ⟨hmem,fun τ hτ => card_le_one.mp h1 τ hτ _ hmem⟩
  change |B.det| = _
  rw [det_terms, hsingle, sum_singleton, abs_term]
  simp [hdiag, abs_of_nonneg (by omega : 0 ≤ d)]

lemma mem_terms {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℤ)
    {σ : Perm κ} (hσ : σ ∈ terms B) (i : κ) : B (σ i) i ≠ 0 :=
  (mem_filter.mp hσ).2 i

lemma tree_minor (hc : Connected A) (hv : cost A < Fintype.card ι)
    (d : ℤ) (hd : 2 ≤ d) (k : ℕ) (r c : Fin k ↪ ι)
    (hn : ((d • (1 : Matrix ι ι ℤ) + A).submatrix r c).det ≠ 0) :
    ∃ σ : Perm (Fin k),
      (∀ i, r (σ i) = c i ∨ A (r (σ i)) (c i) ≠ 0) ∧
      |((d • (1 : Matrix ι ι ℤ) + A).submatrix r c).det| =
        d ^ (univ.filter fun i => r (σ i) = c i).card := by
  let B := (d • (1 : Matrix ι ι ℤ) + A).submatrix r c
  have h1 := tree_terms hc hv d r c
  have hp : (terms B).Nonempty := by
    by_contra h
    change B.det ≠ 0 at hn
    rw [det_terms, not_nonempty_iff_eq_empty.mp h, sum_empty] at hn
    contradiction
  obtain ⟨σ,hσ⟩ := hp
  have hsingle : terms B = {σ} := eq_singleton_iff_unique_mem.mpr
    ⟨hσ,fun τ hτ => card_le_one.mp h1 τ hτ _ hσ⟩
  have hval (i) (hi : r (σ i) ≠ c i) : B (σ i) i = A (r (σ i)) (c i) := by
    simp only [B, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hi, smul_zero, zero_add]
  have hne (i) (hi : r (σ i) ≠ c i) : A (r (σ i)) (c i) ≠ 0 := by
    rw [← hval i hi]
    exact mem_terms B hσ i
  refine ⟨σ, fun i => or_iff_not_imp_left.mpr (hne i), ?_⟩
  change |B.det| = _
  rw [det_terms, hsingle, sum_singleton, abs_term]
  have hentry (i) : |B (σ i) i| = if r (σ i) = c i then d else 1 := by
    split
    · rename_i hi
      simp only [B, Matrix.submatrix_apply, hi, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, (tree_entries hc hv _ _).1 rfl,
        add_zero, abs_of_nonneg (by omega : 0 ≤ d)]
    · rename_i hi
      rw [hval i hi]
      exact (tree_entries hc hv _ _).2 (hne i hi)
  simp only [hentry, Finset.prod_ite, prod_const, one_pow, mul_one]

theorem tree_minors (hc : Connected A) (hv : cost A < Fintype.card ι)
    (d : ℤ) (hd : 2 ≤ d) (k : ℕ) (r c : Fin k ↪ ι)
    (hn : ((d • (1 : Matrix ι ι ℤ) + A).submatrix r c).det ≠ 0) :
    ∃ j : ℕ, |((d • (1 : Matrix ι ι ℤ) + A).submatrix r c).det| = d ^ j := by
  obtain ⟨σ,_,hs⟩ := tree_minor hc hv d hd k r c hn
  exact ⟨_,hs⟩

end ATG.Support

namespace ATG.Support
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Matrix ι ι ℤ}

/-- If a unit minor uses as many rows as the cost, it uses every error
edge exactly once; the injective row map then forbids branching. -/
theorem unit_rows (hc : Connected A) (hv : cost A < Fintype.card ι)
    (d : ℤ) (hd : 2 ≤ d) (t : ℕ) (he : cost A = t) (r c : Fin t ↪ ι)
    (hu : |((d • (1 : Matrix ι ι ℤ) + A).submatrix r c).det| = 1) :
    ∀ i, ∑ j, (A i j)^2 ≤ 1 := by
  obtain ⟨σ,hs,hpow⟩ := tree_minor hc hv d hd t r c (abs_pos.mp (by rw [hu]; decide))
  have hoff (i) : r (σ i) ≠ c i := by
    intro h
    have hpos : 0 < (univ.filter fun i => r (σ i) = c i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hp := pow_lt_pow_right₀ (by omega : 1 < d) hpos
    rw [pow_zero, ← hpow, hu] at hp
    exact lt_irrefl _ hp
  let edge : Fin t → Edge A := fun i =>
    ⟨(r (σ i),c i),hoff i,(hs i).resolve_left (hoff i)⟩
  have hi : Function.Injective edge := by
    intro i j hij
    exact c.injective (congrArg (fun e : Edge A => e.val.2) hij)
  have hcard : Fintype.card (Fin t) = Fintype.card (Edge A) := by
    rw [Fintype.card_fin]
    have h := cost_eq A
    rw [(tree_cost hc hv).2.1, add_zero] at h
    exact he.symm.trans h
  have hsur := ((Fintype.bijective_iff_injective_and_card edge).mpr ⟨hi,hcard⟩).2
  intro i
  have choose (j) (hj : A i j ≠ 0) : ∃ x, r (σ x) = i ∧ c x = j := by
    have hij : i ≠ j := fun h => hj ((tree_entries hc hv i j).1 h)
    obtain ⟨x,hx⟩ := hsur ⟨(i,j),hij,hj⟩
    exact ⟨x,congrArg (fun e : Edge A => e.val.1) hx,congrArg (fun e : Edge A => e.val.2) hx⟩
  by_cases h : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := h
    obtain ⟨x,hx,hx'⟩ := choose j hj
    rw [sum_eq_single j]
    · rw [← sq_abs, (tree_entries hc hv _ _).2 hj]
      decide
    · intro k _ hk
      by_cases h0 : A i k = 0
      · simp [h0]
      obtain ⟨y,hy,hy'⟩ := choose k h0
      have hyx := σ.injective (r.injective (hy.trans hx.symm))
      exact (hk (hy'.symm.trans ((congrArg c hyx).trans hx'))).elim
    · simp
  · push Not at h
    simp [h]

end ATG.Support
