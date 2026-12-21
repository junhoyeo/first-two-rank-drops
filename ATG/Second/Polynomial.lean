module

public import ATG.Second.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Integral polynomials in the second rank loss

Factor the roots at 0 and 1 without changing monicity. Complex roots
are indexed, with multiplicities, by a finite type of the correct size.
-/

namespace ATG.Second

open Polynomial Real Finset

/-- Strip all copies of one specified integral root. -/
theorem strip_root (p : ℤ[X]) (hp : p.Monic) (a : ℤ) :
    ∃ (e : ℕ) (f : ℤ[X]), f.Monic ∧ f.eval a ≠ 0 ∧
      p = (X - C a)^e * f ∧ p.natDegree = e + f.natDegree := by
  by_cases h : p.eval a = 0
  · obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot a from h))
    have hm := (monic_X_sub_C a).of_mul_monic_left (show ((X-C a)*q).Monic by rwa [← hq])
    have hdeg : p.natDegree = 1 + q.natDegree := by
      rw [hq, natDegree_mul (monic_X_sub_C a).ne_zero hm.ne_zero, natDegree_X_sub_C]
    obtain ⟨e,f,hf,hfa,hqf,hd⟩ := strip_root q hm a
    refine ⟨e+1,f,hf,hfa,?_,by omega⟩
    rw [hq, hqf, pow_succ', mul_assoc]
  exact ⟨0,p,hp,h,by simp,by simp⟩
termination_by p.natDegree
decreasing_by omega

/-- Index roots in an arbitrary fixed order, retaining repetitions. -/
noncomputable def factors (p : ℤ[X]) : List ℂ :=
  (p.map (Int.castRingHom ℂ)).roots.toList

theorem factors_length (p : ℤ[X]) : (factors p).length = p.natDegree := by
  unfold factors
  rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) p

noncomputable def rootsAt (p : ℤ[X]) : Fin (factors p).length → ℂ :=
  fun i => (factors p)[i.val]

theorem eval_product (p : ℤ[X]) (hp : p.Monic) (x : ℤ) :
    |((p.eval x : ℤ) : ℝ)| = ∏ i, ‖(x : ℂ) - rootsAt p i‖ := by
  let c := Int.castRingHom ℂ
  have h : ((p.eval x : ℤ) : ℂ) = ∏ i, ((x : ℂ) - rootsAt p i) := by
    change c (p.eval x) = _
    rw [← eval_map_apply, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hp.map c)]
    rw [show (∏ i, ((x : ℂ) - rootsAt p i)) = ((factors p).map ((x : ℂ) - ·)).prod from
      Fin.prod_univ_fun_getElem (factors p) ((x : ℂ) - ·)]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, factors, Multiset.coe_toList]
    rfl
  rw [← Complex.norm_intCast, h, norm_prod]

theorem eval_zero_product (p : ℤ[X]) (hp : p.Monic) :
    |((p.eval 0 : ℤ) : ℝ)| = ∏ i, ‖rootsAt p i‖ := by
  simpa using eval_product p hp 0

theorem eval_negative_product (p : ℤ[X]) (hp : p.Monic) (d : ℤ) :
    |((p.eval (-d) : ℤ) : ℝ)| = ∏ i, ‖((d : ℝ) : ℂ) + rootsAt p i‖ := by
  simpa only [Int.cast_neg, Complex.ofReal_intCast, ← neg_add', norm_neg] using
    eval_product p hp (-d)

theorem pos_products {j : ℕ} (z : Fin j → ℝ) (hz : ∀ i, 0 ≤ z i)
    {a : ℤ} (ha : a ≠ 0) (heq : |(a : ℝ)| = ∏ i, z i) :
    (∀ i, 0 < z i) ∧ 1 ≤ ∏ i, z i := by
  have h : 1 ≤ |(a : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |a| from (Int.add_one_le_of_lt (abs_pos.mpr ha)))
  rw [heq] at h
  refine ⟨?_,h⟩
  have hne := Finset.prod_ne_zero_iff.mp (show ∏ i, z i ≠ 0 by linarith)
  exact fun i => (hz i).lt_of_ne (hne i (mem_univ i)).symm



/-- The upper bound for the logarithm of the value of a monic integral polynomial,
in terms of the squared moduli of its roots, with no condition on its constant term. -/
theorem polynomial_log_bound (f : ℤ[X]) (hf : f.Monic) {d : ℤ} (hd : 0 < d)
    (hn : f.eval (-d) ≠ 0) {S : ℝ}
    (hs : ∑ i, ‖rootsAt f i‖ ^ 2 ≤ S) (hj : (f.natDegree : ℝ) ≤ S) :
    log |((f.eval (-d) : ℤ) : ℝ)| ≤ (f.natDegree : ℝ) * log d + S/d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hz,_⟩ := pos_products _ (fun _ => norm_nonneg _) hn (eval_negative_product f hf d)
  have hj' : ((factors f).length : ℝ) ≤ S := by rwa [factors_length]
  have h := root_log_bound_of_count (rootsAt f) hd0 hj' hz hs
  rw [eval_negative_product f hf d, ← factors_length]
  exact h

/-- Strip zero and one as roots, recording the exact degree identity. -/
theorem factor_zero_one (p : ℤ[X]) (hp : p.Monic) :
    ∃ (e z : ℕ) (f : ℤ[X]), f.Monic ∧ f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0 ∧
      p = X^e * ((X - 1)^z * f) ∧ p.natDegree = e + z + f.natDegree := by
  obtain ⟨e,g,hg,hg0,hp',hd⟩ := strip_root p hp 0
  obtain ⟨z,f,hf,hf1,hg',hd'⟩ := strip_root g hg 1
  refine ⟨e,z,f,hf,?_,hf1,?_,by omega⟩
  · intro h
    apply hg0
    rw [hg', eval_mul, h, mul_zero]
  · simp only [hp', hg', map_zero, map_one, sub_zero]

/-- The logarithm of an integer divisible by a power of two. -/
theorem dvd_log_bound {a : ℤ} {n : ℕ} (ha : a ≠ 0) (h : (2 : ℤ)^n ∣ a) :
    (n : ℝ)*log 2 ≤ log |(a : ℝ)| := by
  have he : (2 : ℤ)^n ≤ |a| := Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ _).mpr h)
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast he)

/-- Remove a power of two from a product with a known odd factor. -/
theorem cancel_odd {a b : ℤ} (ha : ¬(2 : ℤ) ∣ a) {n : ℕ} (h : (2 : ℤ)^n ∣ a*b) :
    (2 : ℤ)^n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hb : (2 : ℤ) ∣ b := (Int.prime_two.dvd_or_dvd
      ((dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero n)).trans h)).resolve_left ha
    obtain ⟨u,rfl⟩ := hb
    rw [pow_succ', mul_left_comm a, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

theorem eval_odd (f : ℤ[X]) {d : ℤ} (hd : (2 : ℤ) ∣ d) (h : |f.eval 0| = 1) :
    ¬ (2 : ℤ) ∣ f.eval (-d) := by
  intro hn
  have hdiff := sub_dvd_eval_sub (-d) 0 f
  rw [sub_zero] at hdiff
  have h0 : (2 : ℤ) ∣ f.eval 0 := (dvd_sub_right hn).mp ((dvd_neg.mpr hd).trans hdiff)
  have := (dvd_abs _ _).mpr h0
  rw [h] at this
  omega

end ATG.Second
