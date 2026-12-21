module

public import ATG.SecondDenom.Wedge
public import ATG.SecondKernel.Bit
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-!
# Denominator bounds via two polynomial rows

Use an odd coordinate transverse to the kernel and a primitive row on the
kernel. The exterior-square congruence is evaluated on two integral image
vectors, one of which has a preimage modulo a power of two. This replaces
the comparison of Smith factors of two distinct lattices.
-/

namespace ATG.Second
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cyclic generator and quotient annihilator, in integral coordinates.
All membership equations permit a nonzero multiplier to clear denominators. -/
structure CycleCertificate (A : Matrix ι ι ℤ) (v : ι → ℤ) (f h : ℤ[X]) : Prop where
  monic : f.Monic
  divides : h ∣ f
  kill : ∀ y : ι → ℤ, v ⬝ᵥ y = 0 → aeval A.mulVecLin f y = 0
  orbit : ∃ w : ι → ℤ,
    (∀ P : ℤ[X], aeval A.mulVecLin P w = 0 ↔ f ∣ P) ∧
    ∀ y : ι → ℤ, v ⬝ᵥ y = 0 → InCycle A.mulVecLin h w y

private theorem shift_row {d : ℤ} {A : Matrix ι ι ℤ} {f : ℤ[X]}
    {L : (ι → ℤ) →ₗ[ℤ] ℤ} {D : (ι → ℤ) →ₗ[ℤ] ℤ[X]}
    (hD : IsDifference A.mulVecLin f L D) (x : ι → ℤ) :
    (D ((d • (1 : Matrix ι ι ℤ) + A) *ᵥ x)).eval (-d) =
      L (aeval A.mulVecLin f x) - f.eval (-d) * L x := by
  rw [add_mulVec, Matrix.smul_mulVec, one_mulVec]
  exact hD.at_shift x d

private theorem project_row {d : ℤ} {A : Matrix ι ι ℤ} {f h : ℤ[X]} {u v : ι → ℤ}
    (cert : CycleCertificate A v f h)
    (hu : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (L : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    (v ⬝ᵥ u) * L (aeval A.mulVecLin f x) = (v ⬝ᵥ x) * (f.eval (-d) * L u) := by
  have hEig : A.mulVecLin u = (-d) • u := by
    rw [add_mulVec, Matrix.smul_mulVec, one_mulVec] at hu
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hu
  have h0 := cert.kill ((v ⬝ᵥ u) • x - (v ⬝ᵥ x) • u) (by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      mul_comm, sub_self])
  have hfu : aeval A.mulVecLin f u = f.eval (-d) • u :=
    Module.End.aeval_apply_of_mem_apply_eq_smul hEig
  rw [map_sub, map_zsmul, map_zsmul, hfu, sub_eq_zero] at h0
  have he := congrArg L h0
  simp only [map_zsmul, smul_eq_mul] at he
  exact he

private theorem cancel_odd {p : ℕ} {x y : ℤ} (hx : Odd x)
    (h : (2 : ℤ)^p ∣ y*x) : (2 : ℤ)^p ∣ y :=
  (hx.isCoprime_two.symm.pow_left).dvd_of_dvd_mul_right h

private theorem arithmetic {p : ℕ} {x a b F f h c : ℤ} (hx : Odd x)
    (hc : c * F = f) (ha : (2 : ℤ)^p * a = -f*x)
    (hw : f ∣ h*(a*F - f*b)) :
    (2 : ℤ)^p ∣ f ∧ (2 : ℤ)^p*c ∣ f*h := by
  by_cases hf : f = 0
  · simp [hf]
  have hf1 : (2 : ℤ)^p ∣ f := by
    apply cancel_odd hx
    exact ⟨-a, by rw [mul_neg, ha]; ring⟩
  have hdiv : f ∣ h*a*F := by
    rw [mul_sub] at hw
    rw [mul_assoc]
    exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_right f b) h)).mp hw
  obtain ⟨s,hs⟩ := hdiv
  have hF : (2 : ℤ)^p ∣ F*h := by
    apply cancel_odd hx
    refine ⟨-s, mul_left_cancel₀ hf ?_⟩
    linear_combination h * F * ha - 2^p * hs
  refine ⟨hf1, ?_⟩
  rw [← hc, mul_assoc, mul_comm ((2 : ℤ)^p)]
  exact mul_dvd_mul_left _ hF

/-- Two independent modular kernel directions force the stated factors in
the evaluations of the two largest cyclic polynomials. -/
theorem denominator_integral (d : ℤ) (A : Matrix ι ι ℤ) (p : ℕ)
    (u v : ι → ℤ) (hu : ∃ a, u ⬝ᵥ a = 1) (hv : ∃ z, v ⬝ᵥ z = 1)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1 : Matrix ι ι ℤ) + A) = 0)
    (hr : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hcount : 2 ≤ smithCount p (d • (1 : Matrix ι ι ℤ) + A))
    (f h : ℤ[X]) (cert : CycleCertificate A v f h) :
    (2 : ℤ)^p ∣ f.eval (-d) ∧ (2 : ℤ)^p * (v ⬝ᵥ u) ∣ f.eval (-d) * h.eval (-d) := by
  let B := d • (1 : Matrix ι ι ℤ) + A
  obtain ⟨x, y, hxy, L, hLu, hLx⟩ := bit_frame u hu B p hcount
  obtain ⟨a, ha⟩ := hu
  obtain ⟨z, hz⟩ := hv
  let U : (ι → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ a
  have hUu : U u = 1 := (dotProduct_comm a u).trans ha
  let T := A.mulVecLin
  let F := U (aeval T f z)
  have hF : (v ⬝ᵥ u) * F = f.eval (-d) := by
    simpa only [hz, hUu, one_mul, mul_one] using project_row cert hr U z
  have hL (t : ι → ℤ) : L (aeval T f t) = 0 := by
    apply mul_left_cancel₀ hc
    simpa only [hLu, mul_zero] using project_row cert hr L t
  have hB (t : ι → ℤ) : v ⬝ᵥ (B *ᵥ t) = 0 := by
    rw [dotProduct_mulVec, show v ᵥ* B = 0 from hl, zero_dotProduct]
  have hy : v ⬝ᵥ y = 0 := by
    have hy' := hB x
    rw [hxy, dotProduct_smul, smul_eq_mul] at hy'
    exact (mul_eq_zero.mp hy').resolve_left (by positivity)
  obtain ⟨D,hD⟩ := exists_difference T f L
  obtain ⟨E,hE⟩ := exists_difference T f U
  have hDy : (2 : ℤ)^p * (D y).eval (-d) = -f.eval (-d)*L x := by
    have h := shift_row (A := A) (d := d) hD x
    change (D (B *ᵥ x)).eval (-d) = L (aeval T f x) - _ at h
    rw [hxy, map_zsmul, ← C_mul', eval_mul, eval_C, hL, zero_sub, ← neg_mul] at h
    exact h
  obtain ⟨w,hw,hcy⟩ := cert.orbit
  have wedge := wedge_dvd cert.monic cert.divides hD hE hw
    (cert.kill y hy) (cert.kill _ (hB z)) (hcy y hy) (hcy _ (hB z))
  have we := Polynomial.eval_dvd (x := -d) wedge
  simp only [eval_mul, eval_sub, B, shift_row hD, shift_row hE] at we
  change _ ∣ h.eval (-d) * ((D y).eval (-d) * (F - f.eval (-d) * U z) -
    (E y).eval (-d) * (L (aeval T f z) - f.eval (-d) * L z)) at we
  rw [hL] at we
  apply arithmetic (b := (D y).eval (-d) * U z - (E y).eval (-d) * L z) hLx hF hDy
  convert we using 1
  ring

end ATG.Second
