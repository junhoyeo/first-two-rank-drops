module

public import ATG.Support.Matchings
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
A determinant bound for connected blocks. Each support entry is counted
once in the incidence matrix. Extra cost (large entries and the diagonal)
gives slack in the corresponding column's product estimate.
-/

open Matrix Finset Equiv

namespace ATG.Support

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def terms (B : Matrix κ κ ℤ) : Finset (Perm κ) :=
  univ.filter fun σ : Perm κ => ∀ i, B (σ i) i ≠ 0

lemma det_terms (B : Matrix κ κ ℤ) :
    B.det = ∑ σ ∈ terms B, (↑(Perm.sign σ) : ℤ) * ∏ i, B (σ i) i := by
  rw [Matrix.det_apply']
  symm
  apply Finset.sum_subset (filter_subset _ _)
  intro σ h hσ
  obtain ⟨i,hi⟩ : ∃ i, B (σ i) i = 0 := by
    simpa [terms] using hσ
  rw [Finset.prod_eq_zero (f := fun j => B (σ j) j) (mem_univ i) hi, mul_zero]

lemma abs_term (B : Matrix κ κ ℤ) (σ : Perm κ) :
    |(↑(Perm.sign σ) : ℤ) * ∏ i, B (σ i) i| = ∏ i, |B (σ i) i| := by
  rw [abs_mul, Finset.abs_prod, ← Int.natCast_natAbs, Int.units_natAbs, Nat.cast_one,
    one_mul]

lemma terms_bound (d : ℤ) (A : Matrix ι ι ℤ) (r c : κ ↪ ι) :
    (terms ((d • (1 : Matrix ι ι ℤ) + A).submatrix r c)).card ≤
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (incidence A).mulVecLin) := by
  apply card_matchings (r := r) (c := c)
  intro σ hσ i
  have h := (mem_filter.mp hσ).2 i
  by_cases hi : r (σ i) = c i
  · exact Or.inl hi
  · exact Or.inr (by simpa only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hi, smul_zero, zero_add] using h)

def excess (A : Matrix ι ι ℤ) (j : ι) : ℕ :=
  ∑ i, ((A i j).natAbs ^ 2 - weight A i j)

lemma cost_eq (A : Matrix ι ι ℤ) :
    cost A = Fintype.card (Edge A) + ∑ j, excess A j := by
  rw [card_edge]
  unfold excess cost
  rw [Finset.sum_comm (f := fun j i => (A i j).natAbs ^ 2 - weight A i j)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Nat.add_sub_of_le (weight_le A i j)).symm

omit [Fintype ι] [DecidableEq ι] in
lemma int_pow_bound (d : ℤ) (hd : 2 ≤ d) (n : ℕ) :
    d + n ≤ d ^ (n+1) ∧ (0 < n → d + n < d ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : d + ((n:ℤ)+1) < d ^ (n+1) * d := by
      nlinarith [ih.1, (show (0:ℤ) ≤ n by omega)]
    exact ⟨h.le, fun _ => h⟩

lemma entry_bound (d : ℤ) (hd : 2 ≤ d) (A : Matrix ι ι ℤ) (i j : ι) :
    |(d • (1 : Matrix ι ι ℤ) + A) i j| ≤ d ^ (excess A j+1) ∧
    (|(d • (1 : Matrix ι ι ℤ) + A) i j| = d ^ (excess A j+1) →
      i = j ∧ excess A j = 0) := by
  have h := Finset.single_le_sum (s := univ)
    (f := fun u => (A u j).natAbs ^ 2 - weight A u j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change _ ≤ excess A j at h
  have hn : (A i j).natAbs ≤ (A i j).natAbs ^ 2 := by nlinarith
  have ha : ((A i j).natAbs : ℤ) = |A i j| := Int.natCast_natAbs _
  obtain ⟨h1,h2⟩ := int_pow_bound d hd (excess A j)
  by_cases he : i = j
  · subst i
    simp [weight] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h3 := abs_add_le d (A j j)
    rw [abs_of_nonneg (by omega : 0 ≤ d)] at h3
    exact ⟨by omega, fun he => ⟨trivial,by by_contra hne; have := h2 (by omega); omega⟩⟩
  · have hw : weight A i j ≤ 1 := by unfold weight; split <;> omega
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero, zero_add]
    omega

lemma term_bound (d : ℤ) (hd : 2 ≤ d) (A : Matrix ι ι ℤ)
    (σ : Perm ι) (hσ : σ ∈ terms (d • (1 : Matrix ι ι ℤ) + A)) :
    let U := d ^ ((∑ j, excess A j) + Fintype.card ι)
    let w := ∏ j, |(d • (1 : Matrix ι ι ℤ) + A) (σ j) j|
    w ≤ U ∧ (w = U → σ = 1 ∧ ∑ j, excess A j = 0) := by
  let w := fun j => |(d • (1 : Matrix ι ι ℤ) + A) (σ j) j|
  let u := fun j => d ^ (excess A j+1)
  have hle (j : ι) (_ : j ∈ univ) : w j ≤ u j := (entry_bound d hd A _ _).1
  have hp (j : ι) (_ : j ∈ univ) : 0 < w j := abs_pos.mpr ((mem_filter.mp hσ).2 j)
  have heq : ∏ j, u j = d ^ ((∑ j, excess A j) + Fintype.card ι) := by
    simp [u, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  dsimp only
  rw [← heq]
  refine ⟨Finset.prod_le_prod₀ (fun j hj => (hp j hj).le) hle, ?_⟩
  intro he
  have hf (j : ι) : σ j = j ∧ excess A j = 0 := by
    apply (entry_bound d hd A _ _).2
    apply (hle j (mem_univ _)).eq_of_not_lt
    intro hlt
    exact (Finset.prod_lt_prod₀ hp hle ⟨j, mem_univ j, hlt⟩).ne he
  exact ⟨Equiv.ext fun j => (hf j).1, sum_eq_zero fun j _ => (hf j).2⟩

end ATG.Support

namespace ATG.Support
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_terms_bound (d : ℤ) (hd : 2 ≤ d) (A : Matrix ι ι ℤ) :
    let B := d • (1 : Matrix ι ι ℤ) + A
    let U := d ^ ((∑ j, excess A j) + Fintype.card ι)
    |B.det| ≤ ((terms B).card:ℤ) * U ∧
    (|B.det| = ((terms B).card:ℤ) * U → B.det ≠ 0 →
      (terms B).card ≤ 1 ∧ (∑ j, excess A j) = 0) := by
  intro B U
  let w := fun σ : Perm ι => ∏ j, |B (σ j) j|
  have h1 : |B.det| ≤ ∑ σ ∈ terms B, w σ := by
    rw [det_terms]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun σ _ => (abs_term B σ).le
  have h2 (σ) (hσ : σ ∈ terms B) : w σ ≤ U := (term_bound d hd A σ hσ).1
  have h3 := sum_le_sum h2
  rw [sum_const, nsmul_eq_mul] at h3
  refine ⟨h1.trans h3, ?_⟩
  intro he hn
  have hall (σ) (hσ : σ ∈ terms B) : σ = 1 ∧ ∑ j, excess A j = 0 := by
    apply (term_bound d hd A σ hσ).2
    apply (h2 σ hσ).eq_of_not_lt
    intro hlt
    have hlt' := sum_lt_sum h2 ⟨σ,hσ,hlt⟩
    rw [sum_const, nsmul_eq_mul] at hlt'
    exact (h1.trans_lt hlt').ne he
  have hpos : (terms B).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul] at he
    exact hn (abs_eq_zero.mp he)
  obtain ⟨σ,hσ⟩ := hpos
  exact ⟨card_le_one.mpr (fun x hx y hy => (hall x hx).1.trans (hall y hy).1.symm),
    (hall σ hσ).2⟩

lemma one_term_strict (d : ℤ) (hd : 2 ≤ d) (A : Matrix ι ι ℤ)
    (hn : (d • (1 : Matrix ι ι ℤ) + A).det ≠ 0)
    (hu : (terms (d • (1 : Matrix ι ι ℤ) + A)).card ≤ 1)
    (ha : ∑ j, excess A j ≠ 0)
    (hc : (∑ j, excess A j) + Fintype.card ι = cost A + 1) :
    |(d • (1 : Matrix ι ι ℤ) + A).det| < 2 * d ^ cost A := by
  let B := d • (1 : Matrix ι ι ℤ) + A
  have hp : 0 < d := by omega
  obtain ⟨i,hi⟩ : ∃ i, excess A i ≠ 0 := by
    by_contra! h
    exact ha (sum_eq_zero fun j _ => h j)
  have hp' : (terms B).Nonempty := by
    by_contra he
    change B.det ≠ 0 at hn
    rw [det_terms, not_nonempty_iff_eq_empty.mp he, sum_empty] at hn
    contradiction
  obtain ⟨σ,hσ⟩ := hp'
  have hsingle : terms B = {σ} := eq_singleton_iff_unique_mem.mpr
    ⟨hσ,fun τ hτ => card_le_one.mp hu τ hτ σ hσ⟩
  let w := fun j => |B (σ j) j|
  let u := fun j => d ^ (excess A j+1)
  have hsub : w i ≤ d + (excess A i : ℤ) := by
    have h := Finset.single_le_sum (s := univ)
      (f := fun x => (A x i).natAbs ^ 2 - weight A x i)
      (fun _ _ => Nat.zero_le _) (mem_univ (σ i))
    change _ ≤ excess A i at h
    have h1 : (A (σ i) i).natAbs ≤ (A (σ i) i).natAbs ^ 2 := by nlinarith
    have h2 : ((A (σ i) i).natAbs : ℤ) = |A (σ i) i| := Int.natCast_natAbs _
    change |B (σ i) i| ≤ _
    by_cases he : σ i = i
    · rw [he] at h h1 h2 ⊢
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h3 := abs_add_le d (A i i)
      rw [abs_of_nonneg hp.le] at h3
      simp [weight] at h
      omega
    · have hw : weight A (σ i) i ≤ 1 := by unfold weight; split <;> omega
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero, zero_add]
      omega
  have hwi : d * w i < 2 * u i := by
    unfold u
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have h0 := (int_pow_bound d hd m).1
    rw [hm, pow_succ', ← mul_assoc, mul_comm (2:ℤ), mul_assoc]
    apply mul_lt_mul_of_pos_left _ hp
    rw [hm, Nat.cast_succ] at hsub
    omega
  have hu' : (∏ j, u j) = d ^ (cost A+1) := by
    simp [u, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hc]
  change |B.det| < _
  rw [det_terms, hsingle, sum_singleton, abs_term]
  change ∏ j, w j < _
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [show d * (2 * d ^ cost A) = 2 * (∏ j, u j) by rw [hu', pow_succ']; ring]
  rw [← mul_prod_erase _ w (mem_univ i), ← mul_prod_erase _ u (mem_univ i),
    ← mul_assoc, ← mul_assoc]
  have hv : 0 < ∏ j ∈ univ.erase i, w j :=
    prod_pos fun j _ => abs_pos.mpr ((mem_filter.mp hσ).2 j)
  exact (mul_lt_mul_of_pos_right hwi hv).trans_le
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun j _ => (entry_bound d hd A (σ j) j).1)) (by unfold u; positivity))

theorem det_strict [Nonempty ι] {A : Matrix ι ι ℤ} (hc : Connected A)
    (d : ℤ) (hd : 2 ≤ d) (hn : (d • (1 : Matrix ι ι ℤ) + A).det ≠ 0)
    (hv : Fintype.card ι ≤ cost A) :
    |(d • (1 : Matrix ι ι ℤ) + A).det| < 2 * d ^ cost A := by
  let B := d • (1 : Matrix ι ι ℤ) + A
  let s := Module.finrank (ZMod 2) (LinearMap.ker (incidence A).mulVecLin)
  let e := Fintype.card (Edge A)
  let v := Fintype.card ι
  let a := ∑ j, excess A j
  have hcost : cost A = e + a := cost_eq A
  have hker : s + v ≤ e + 1 := kernel_bound hc
  have ht : (terms B).card ≤ 2 ^ s :=
    terms_bound d A (Function.Embedding.refl ι) (Function.Embedding.refl ι)
  have hp : 0 < d := by omega
  obtain ⟨hs,he⟩ := sum_terms_bound d hd A
  by_cases heq : |B.det| = ((terms B).card:ℤ) * d ^ (a + v)
  · obtain ⟨h1,h2⟩ := he heq hn
    change (terms B).card ≤ 1 at h1
    change a = 0 at h2
    change |B.det| < _
    rw [heq, h2, zero_add]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by omega : ((terms B).card:ℤ) < 2)
      (pow_le_pow_right₀ (by omega : 1 ≤ d) hv) (by positivity) (by positivity)
  · have hst : |B.det| < ((terms B).card:ℤ) * d ^ (a + v) := lt_of_le_of_ne hs heq
    by_cases hz : s = 0
    · rw [hz,pow_zero] at ht
      by_cases ha : a = 0
      · refine hst.trans_le ?_
        rw [ha,zero_add]
        exact mul_le_mul (by omega : ((terms B).card:ℤ) ≤ 2)
          (pow_le_pow_right₀ (by omega : 1 ≤ d) hv) (by positivity) (by positivity)
      · have hsub : a + v ≤ cost A + 1 := by omega
        by_cases hev : v ≤ e
        · refine hst.trans_le ?_
          exact mul_le_mul (by omega : ((terms B).card:ℤ) ≤ 2)
            (pow_le_pow_right₀ (by omega : 1 ≤ d) (by omega)) (by positivity) (by positivity)
        · exact one_term_strict d hd A hn ht ha (by change a + v = _; omega)
    · refine hst.trans_le ?_
      obtain ⟨s',hs'⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have ht' : ((terms B).card:ℤ) ≤ 2 * d ^ s' := by
        have ht2 : ((terms B).card:ℤ) ≤ (2:ℤ)^s := by exact_mod_cast ht
        rw [hs',pow_succ'] at ht2
        exact ht2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) hd _) (by decide))
      refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ d ^ (a+v))).trans ?_
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega)) (by decide)

end ATG.Support
