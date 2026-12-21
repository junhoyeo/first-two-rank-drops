module

public import ATG.SecondDenom.Integral
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Clearing a rational cyclic generator and its orbit polynomials
-/

namespace ATG.Second
open Polynomial Matrix
variable {ι : Type*} [Fintype ι]

/-- Entrywise inclusion of the integral lattice into its rational vector space. -/
def rationalVec : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x := fun i => (x i : ℚ)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro m x; funext i; simp

omit [Fintype ι] in
theorem rationalVec_injective : Function.Injective (rationalVec (ι := ι)) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

/-- An integral vector represents a nonzero integer multiple of any given
rational vector. -/
theorem clear_vector (x : ι → ℚ) : ∃ (m : ℤ) (w : ι → ℤ), m ≠ 0 ∧ rationalVec w = m • x := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose w hw using hm
  exact ⟨m, w, nonZeroDivisors.ne_zero m.property, funext hw⟩

/-- Polynomial evaluation commutes with the inclusion of integer vectors. -/
theorem rationalVec_aeval (A : Matrix ι ι ℤ) (P : ℤ[X]) (x : ι → ℤ) :
    rationalVec (aeval A.mulVecLin P x) =
      aeval (A.map (algebraMap ℤ ℚ)).mulVecLin (P.map (algebraMap ℤ ℚ)) (rationalVec x) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, aeval_C, aeval_C]
    change rationalVec (a • x) = ((algebraMap ℤ ℚ) a) • rationalVec x
    rw [map_zsmul, algebraMap_smul]
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, Polynomial.map_mul, Polynomial.map_X, map_mul (aeval A.mulVecLin),
      map_mul (aeval (A.map (algebraMap ℤ ℚ)).mulVecLin), aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, ← ih]
    exact funext fun i => RingHom.map_mulVec (algebraMap ℤ ℚ) _ _ i

/-- The rational orbit condition needed for the second denominator. -/
theorem cycle_of_rat (A : Matrix ι ι ℤ) (v : ι → ℤ) (f h : ℤ[X])
    (hf : f.Monic) (hh : h ∣ f)
    (x : ι → ℚ)
    (hgen : ∀ q : ℚ[X], aeval (A.map (algebraMap ℤ ℚ)).mulVecLin q x = 0 ↔
      f.map (algebraMap ℤ ℚ) ∣ q)
    (hkill : ∀ y : ι → ℤ, v ⬝ᵥ y = 0 →
      aeval (A.map (algebraMap ℤ ℚ)).mulVecLin (f.map (algebraMap ℤ ℚ)) (rationalVec y) = 0)
    (hcyc : ∀ y : ι → ℤ, v ⬝ᵥ y = 0 → ∃ q : ℚ[X],
      aeval (A.map (algebraMap ℤ ℚ)).mulVecLin (h.map (algebraMap ℤ ℚ)) (rationalVec y) =
      aeval (A.map (algebraMap ℤ ℚ)).mulVecLin q x) :
    CycleCertificate A v f h := by
  obtain ⟨m,w,hm,hw⟩ := clear_vector x
  let T := (A.map (algebraMap ℤ ℚ)).mulVecLin
  refine ⟨hf, hh, ?_, w, ?_, ?_⟩
  · intro y hy
    apply rationalVec_injective
    rw [rationalVec_aeval, hkill y hy, map_zero]
  · intro P
    rw [← rationalVec_injective.eq_iff, rationalVec_aeval, map_zero, hw, map_zsmul,
      ← Polynomial.map_dvd_map (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)) hf, ← hgen]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero, or_iff_right (Int.cast_ne_zero.mpr hm)]
  · intro y hy
    obtain ⟨q,hq⟩ := hcyc y hy
    obtain ⟨k, hk, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
    refine ⟨k*m, IsLocalization.integerNormalization (nonZeroDivisors ℤ) q,
      mul_ne_zero (nonZeroDivisors.ne_zero hk) hm, ?_⟩
    apply rationalVec_injective
    rw [map_zsmul, rationalVec_aeval, rationalVec_aeval, hp, hw, hq, map_zsmul]
    rw [map_zsmul (aeval T : ℚ[X] →ₐ[ℚ] Module.End ℚ (ι → ℚ)), LinearMap.smul_apply, mul_smul, smul_comm]

end ATG.Second
