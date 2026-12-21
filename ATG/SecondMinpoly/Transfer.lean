module

public import ATG.SecondCyclic.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
A real annihilator on a spanning rational form descends coefficient by
coefficient. Applying a Q-linear functional taking 1 to 1 keeps its top
coefficient and hence does not introduce a zero polynomial.
-/

namespace ATG.Second.Minpoly

open Polynomial Module

variable {V E : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup E] [Module ℝ E]

theorem descend (T : Module.End ℚ V) (S : Module.End ℝ E)
    (J : V → E) (hJ : ∀ x, J (T x) = S (J x))
    (test : ∀ (x : V), x ≠ 0 → ∃ (f : E →ₗ[ℝ] ℝ) (g : V →ₗ[ℚ] ℚ),
      (∀ y, f (J y) = g y) ∧ g x ≠ 0)
    (p : ℝ[X]) (hp : p.Monic) (hkill : aeval S p = 0) :
    (minpoly ℚ T).natDegree ≤ p.natDegree := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  let q : ℚ[X] := ∑ i ∈ Finset.range (p.natDegree + 1), C (L (p.coeff i)) * X^i
  have hq : q ≠ 0 := by
    have he : q.coeff p.natDegree = 1 := by
      simp [q, Polynomial.finsetSum_coeff,
        hp.coeff_natDegree, hL]
    intro hz
    simp [hz] at he
  have hdeg : q.natDegree ≤ p.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hpow (i : ℕ) (x : V) : J ((T^i) x) = (S^i) (J x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ' S, Module.End.mul_apply, Module.End.mul_apply,
        hJ, ih]
  have hk : aeval T q = 0 := by
    apply LinearMap.ext
    intro x
    change aeval T q x = 0
    by_contra hz
    obtain ⟨f,g,hf,hne⟩ := test _ hz
    have hsum := congrArg (fun B : Module.End ℝ E => f (B (J x))) hkill
    simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, LinearMap.zero_apply, map_zero, smul_eq_mul] at hsum
    have hzero := congrArg L hsum
    rw [map_sum, map_zero] at hzero
    apply hne
    rw [← hzero]
    simp only [q, map_sum, map_mul, map_pow, aeval_X, aeval_C, LinearMap.sum_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpow, hf, mul_comm (p.coeff i), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ T hk) hq).trans hdeg

theorem transfer [FiniteDimensional ℚ V] [FiniteDimensional ℝ E]
    (T : Module.End ℚ V) (S : Module.End ℝ E)
    (J : V → E) (hJ : ∀ x, J (T x) = S (J x))
    (ha : ∀ x y, J (x+y) = J x + J y)
    (hs : ∀ (a : ℚ) x, J (a • x) = (a:ℝ) • J x)
    (span : ∀ (f : Module.End ℝ E), (∀ x, f (J x) = 0) → f = 0)
    (test : ∀ (x : V), x ≠ 0 → ∃ (f : E →ₗ[ℝ] ℝ) (g : V →ₗ[ℚ] ℚ),
      (∀ y, f (J y) = g y) ∧ g x ≠ 0) :
    (minpoly ℚ T).map (algebraMap ℚ ℝ) = minpoly ℝ S := by
  have hmono := minpoly.monic (LinearMap.isIntegral T)
  have he (p : ℚ[X]) (x : V) : J (aeval T p x) =
      aeval S (p.map (algebraMap ℚ ℝ)) (J x) := by
    induction p using Polynomial.induction_on with
    | C a => simpa using hs a x
    | add p q hp hq => simp only [map_add, Polynomial.map_add,
        LinearMap.add_apply, ha, hp, hq]
    | monomial n a ih =>
      rw [pow_succ', mul_left_comm, map_mul (aeval T), aeval_X,
        Module.End.mul_apply, hJ, ih]
      simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X, Module.End.mul_apply]
  have hz : J 0 = 0 := by simpa using hs 0 0
  have hk : aeval S ((minpoly ℚ T).map (algebraMap ℚ ℝ)) = 0 := by
    apply span
    intro x
    rw [← he, minpoly.aeval, LinearMap.zero_apply, hz]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral S))
    (hmono.map _) (minpoly.dvd ℝ S hk) ?_
  rw [hmono.natDegree_map]
  exact descend T S J hJ test _ (minpoly.monic (LinearMap.isIntegral S)) (minpoly.aeval ℝ S)

end ATG.Second.Minpoly
