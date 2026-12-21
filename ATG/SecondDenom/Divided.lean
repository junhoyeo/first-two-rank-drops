module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Polynomial divided differences on a cyclic quotient

Given a linear form `L`, form the polynomial-valued row `D` representing
`L (f(T)-f(X))/(T-X)`. Reduction modulo `f` then intertwines the actions
of `T` and `X` on vectors killed by `f(T)`.
-/

namespace ATG.Second
open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- Divided differences, defined through their exact intertwining identity. -/
def IsDifference (T : Module.End ℤ V) (f : ℤ[X]) (L : V →ₗ[ℤ] ℤ) (D : V →ₗ[ℤ] ℤ[X]) : Prop :=
  ∀ x, D (T x) - X * D x = C (L (aeval T f x)) - f * C (L x)

private noncomputable def constRow (L : V →ₗ[ℤ] ℤ) : V →ₗ[ℤ] ℤ[X] where
  toFun x := C (L x)
  map_add' := by simp
  map_smul' := by
    intro c x
    simp only [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, C_mul']

private noncomputable def xRow (D : V →ₗ[ℤ] ℤ[X]) : V →ₗ[ℤ] ℤ[X] where
  toFun x := X * D x
  map_add' := by simp [mul_add]
  map_smul' := by
    intro c x
    simp only [map_smul, RingHom.id_apply, mul_smul_comm]

theorem exists_difference (T : Module.End ℤ V) (f : ℤ[X]) (L : V →ₗ[ℤ] ℤ) :
    ∃ D, IsDifference T f L D := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨0, fun x => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨D,hD⟩ := hp
    obtain ⟨E,hE⟩ := hq
    refine ⟨D+E, fun x => ?_⟩
    simp only [LinearMap.add_apply, map_add]
    linear_combination hD x + hE x
  | monomial n a ih =>
    let p := C a * X^n
    obtain ⟨D,hD⟩ := ih
    refine ⟨xRow D + constRow (L.comp (aeval T p)), fun x => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul (aeval T) p X, aeval_X, Module.End.mul_apply]
    change X * D (T x) + C (L (aeval T p (T x))) - X * (X * D x + C (L (aeval T p x))) =
      C (L (aeval T p (T x))) - p * X * C (L x)
    have hi : D (T x) - X * D x = C (L (aeval T p x)) - p * C (L x) := hD x
    linear_combination X * hi

/-- On the annihilated space, the row is a polynomial-module homomorphism
after reduction modulo the annihilator. -/
theorem IsDifference.intertwine {T : Module.End ℤ V} {f : ℤ[X]} {L : V →ₗ[ℤ] ℤ}
    {D : V →ₗ[ℤ] ℤ[X]} (hD : IsDifference T f L D) (x : V) (hx : aeval T f x = 0)
    (g : ℤ[X]) : f ∣ D (aeval T g x) - g * D x := by
  induction g using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change f ∣ D (a • x) - C a * D x
    rw [map_zsmul, C_mul', sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, add_mul, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a ih =>
    let p := C a * X^n
    have hzero : aeval T f (aeval T p x) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
    have h := hD (aeval T p x)
    rw [hzero, map_zero, map_zero] at h
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, Module.End.mul_apply]
    obtain ⟨u, hu⟩ := ih
    change D (aeval T p x) - p * D x = f * u at hu
    refine ⟨X*u - C (L (aeval T p x)), ?_⟩
    change D (T (aeval T p x)) - X * p * D x = _
    linear_combination h + X * hu

/-- Evaluation of the divided difference at the scalar shift. -/
theorem IsDifference.at_shift {T : Module.End ℤ V} {f : ℤ[X]} {L : V →ₗ[ℤ] ℤ}
    {D : V →ₗ[ℤ] ℤ[X]} (hD : IsDifference T f L D) (x : V) (d : ℤ) :
    (D (d • x + T x)).eval (-d) = L (aeval T f x) - f.eval (-d) * L x := by
  have h := congrArg (Polynomial.eval (-d)) (hD x)
  simp only [eval_sub, eval_mul, eval_X, eval_C] at h
  rw [map_add, map_zsmul, ← C_mul', eval_add, eval_mul, eval_C]
  linear_combination h

end ATG.Second
