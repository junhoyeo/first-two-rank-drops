module

public import ATG.Second.Reduction
public import ATG.SchurBound.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-!
# Energy and trace across the cyclic decomposition
-/

namespace ATG.Second
open Polynomial Finset Real

theorem roots_sum (f : ℤ[X]) (w : ℂ → ℝ) :
    (∑ i, w (rootsAt f i)) = (((f.map (Int.castRingHom ℂ)).roots.map w).sum) := by
  change (∑ i : Fin (factors f).length, w ((factors f)[i.val])) = _
  rw [Fin.sum_univ_fun_getElem, ← Multiset.sum_coe, ← Multiset.map_coe,
    factors,Multiset.coe_toList]

theorem roots_mul_sum (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic) (w : ℂ → ℝ) :
    (∑ i, w (rootsAt (p*q) i)) = (∑ i, w (rootsAt p i)) + ∑ i, w (rootsAt q i) := by
  rw [roots_sum,roots_sum,roots_sum,Polynomial.map_mul,
    roots_mul (mul_ne_zero (hp.map _).ne_zero (hq.map _).ne_zero),
    Multiset.map_add, Multiset.sum_add]

theorem cost_mul (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic) :
    rootCost (p*q) = rootCost p + rootCost q := roots_mul_sum p q hp hq (fun z => ‖z‖^2)

theorem trace_mul (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic) :
    rootTrace (p*q) = rootTrace p + rootTrace q := roots_mul_sum p q hp hq Complex.re

theorem cost_nonneg (p : ℤ[X]) : 0 ≤ rootCost p := sum_nonneg fun _ _ => sq_nonneg _

theorem cost_dvd {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (h : p ∣ q) :
    rootCost p ≤ rootCost q := by
  obtain ⟨u,rfl⟩ := h
  rw [cost_mul p u hp (hp.of_mul_monic_left hq)]
  exact le_add_of_nonneg_right (cost_nonneg _)

theorem trace_linear (c : ℤ) : rootTrace (X - C c) = (c : ℝ) := by
  unfold rootTrace
  rw [roots_sum _ Complex.re]
  rw [Polynomial.map_sub, map_X, map_C, roots_X_sub_C]
  simp

theorem cost_linear (c : ℤ) : rootCost (X - C c) = (c : ℝ)^2 := by
  unfold rootCost
  rw [roots_sum _ (fun z => ‖z‖^2)]
  rw [Polynomial.map_sub, map_X, map_C, roots_X_sub_C]
  simp [Complex.norm_intCast]

theorem trace_X_pow (l : ℕ) : rootTrace (X^l) = 0 := by
  unfold rootTrace
  rw [roots_sum _ Complex.re]
  simp [Multiset.nsmul_singleton,Multiset.map_replicate]

theorem cost_X_pow (l : ℕ) : rootCost (X^l) = 0 := by
  unfold rootCost
  rw [roots_sum _ (fun z => ‖z‖^2)]
  simp [Multiset.nsmul_singleton,Multiset.map_replicate]

theorem trace_one_pow (l : ℕ) : rootTrace ((X-1)^l) = l := by
  induction l with
  | zero => simpa using trace_X_pow 0
  | succ l ih =>
    have hh : Monic (X-1 : ℤ[X]) := by simpa using monic_X_sub_C (1 : ℤ)
    rw [pow_succ,trace_mul _ _ (hh.pow _) hh,ih]
    have ht : rootTrace (X-1) = 1 := by simpa using trace_linear 1
    simp [ht]

theorem cost_unit_dvd {p q : ℤ[X]} (h : p ∣ q) (hq : q.Monic)
    (hu : ∀ i, ‖rootsAt q i‖ ≤ 1) : ∀ i, ‖rootsAt p i‖ ≤ 1 := by
  intro i
  have hmem : rootsAt p i ∈ (p.map (Int.castRingHom ℂ)).roots := by
    have hh : rootsAt p i ∈ factors p := List.getElem_mem _
    change rootsAt p i ∈ (p.map (Int.castRingHom ℂ)).roots.toList at hh
    simpa using hh
  have hd : p.map (Int.castRingHom ℂ) ∣ q.map (Int.castRingHom ℂ) := Polynomial.map_dvd _ h
  have hr : rootsAt p i ∈ (q.map (Int.castRingHom ℂ)).roots :=
    (mem_roots (hq.map _).ne_zero).mpr (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (isRoot_of_mem_roots hmem)).trans hd))
  have hlist : rootsAt p i ∈ factors q := by simpa [factors] using hr
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hlist
  rw [← he]
  exact hu ⟨j,hj⟩



/-- Removing zero roots leaves energy and trace unchanged. The remaining
degree and absolute trace are each bounded by the root energy. -/
theorem residual_bounds {l : ℕ} {f : ℤ[X]} (hf : f.Monic) (h0 : f.eval 0 ≠ 0) :
    (f.natDegree : ℝ) ≤ rootCost (X^l*f) ∧
    |rootTrace (X^l*f)| ≤ rootCost (X^l*f) := by
  rw [cost_mul _ _ (monic_X_pow l) hf, trace_mul _ _ (monic_X_pow l) hf,
    cost_X_pow, trace_X_pow, zero_add, zero_add]
  obtain ⟨hz,hp⟩ := pos_products _ (fun _ => norm_nonneg _) h0 (eval_zero_product f hf)
  have hj := product_count _ hz hp
  constructor
  · rw [← factors_length]
    exact hj
  have hsum := sum_le_sum (s := univ) fun i _ =>
    show 2 * |(rootsAt f i).re| ≤ ‖rootsAt f i‖^2 + 1 by
      nlinarith [sq_nonneg (‖rootsAt f i‖ - 1),Complex.abs_re_le_norm (rootsAt f i)]
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum
  exact (abs_sum_le_sum_abs _ _).trans (by unfold rootCost; linarith)

theorem residual_trace (p : ℤ[X]) (hp : p.Monic) :
    |rootTrace p| ≤ rootCost p := by
  obtain ⟨e,f,hf,h0,he,_⟩ := strip_root p hp 0
  simp only [map_zero,sub_zero] at he
  rw [he]
  exact (residual_bounds hf h0).2

theorem trace_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    rootTrace A.charpoly = (A.trace : ℝ) := by
  unfold rootTrace
  rw [roots_sum _ Complex.re]
  let B := A.map (Int.castRingHom ℂ)
  have he : A.charpoly.map (Int.castRingHom ℂ) = B.charpoly := by
    exact (Matrix.charpoly_map _ _).symm
  rw [he]
  have ht := congrArg Complex.re (Matrix.trace_eq_sum_roots_charpoly B)
  change (B.charpoly.roots.map Complex.reCLM).sum = _
  rw [← map_multiset_sum,Complex.reCLM_apply,← ht]
  simp [B, Matrix.trace]



theorem cost_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    rootCost A.charpoly ≤ ∑ i, ∑ j, (A i j : ℝ)^2 := by
  unfold rootCost
  rw [roots_sum _ (fun z => ‖z‖^2), ← Matrix.charpoly_map]
  simpa [Complex.norm_intCast] using schur_bound (A.map (Int.castRingHom ℂ))

/-- Splitting off the integral eigenvalue at −d accounts for its full
energy, so the remaining spectral energy is at most S. -/
theorem cost_remainder {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (d : ℤ) (S : ℝ) (g D : ℤ[X]) (hg : g.Monic) (hD : D.Monic)
    (hchar : A.charpoly = (X-C (-d)) * (g*D))
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = S + (d : ℝ)^2) :
    rootCost g ≤ S := by
  have h := cost_charpoly A
  rw [hchar,cost_mul _ _ (monic_X_sub_C _) (hg.mul hD),cost_linear,Int.cast_neg,
    neg_sq,cost_mul _ _ hg hD,hS] at h
  linarith [cost_nonneg D]

/-- Trace accounting including the multiplicity of the root at 1. -/
theorem trace_remainder {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (d : ℤ) (g D : ℤ[X]) (hg : g.Monic) (hD : D.Monic)
    (hchar : A.charpoly = (X-C (-d)) * (g*D))
    (l z : ℕ) (f : ℤ[X]) (hf : f.Monic) (hf1 : f.eval 1 ≠ 0)
    (he : g = X^l * ((X-1)^z*f)) :
    rootTrace f ≤ (d : ℝ) + A.trace + rootCost D - (if g.eval 1 = 0 then 1 else 0) := by
  have h := trace_charpoly A
  have hm : Monic (X-1 : ℤ[X]) := by simpa using monic_X_sub_C (1 : ℤ)
  rw [hchar,trace_mul _ _ (monic_X_sub_C _) (hg.mul hD),trace_linear,Int.cast_neg,
    trace_mul _ _ hg hD,he,trace_mul _ _ (monic_X_pow _) ((hm.pow _).mul hf),
    trace_mul _ _ (hm.pow _) hf,trace_X_pow,trace_one_pow] at h
  have hl := (abs_le.mp (residual_trace D hD)).1
  split
  · rename_i hz
    have hzp : z ≠ 0 := by
      intro hz0
      subst z
      simp [he,hf1] at hz
    have h₁ : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith
  · linarith [Nat.cast_nonneg (α := ℝ) z]

end ATG.Second
