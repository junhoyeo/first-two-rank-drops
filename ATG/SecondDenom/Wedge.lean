module

public import ATG.SecondDenom.Divided

@[expose] public section

/-!
# Clearing two denominators at once

If `h` annihilates the quotient by a maximal cyclic subspace, a single
factor of `h` kills the exterior square of the divided-difference rows
modulo `f`. Monicity lets us cancel all scalar denominators before evaluation.
-/

namespace ATG.Second
open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℤ V]
variable {T : Module.End ℤ V} {f h : ℤ[X]} {w y z : V}
variable {L L' : V →ₗ[ℤ] ℤ} {D E : V →ₗ[ℤ] ℤ[X]}

/-- The image of a vector under `h(T)` lies in the rational cyclic subspace. -/
def InCycle (T : Module.End ℤ V) (h : ℤ[X]) (w y : V) : Prop :=
  ∃ (m : ℤ) (P : ℤ[X]), m ≠ 0 ∧ m • aeval T h y = aeval T P w

/-- If the generator has annihilator `f`, the polynomial on the right
side is itself a multiple of `h`. -/
theorem InCycle.split (hcyc : InCycle T h w y) (hh : h ∣ f) (hf : f ≠ 0)
    (hw : ∀ P : ℤ[X], aeval T P w = 0 → f ∣ P)
    (hy : aeval T f y = 0) :
    ∃ (m : ℤ) (P : ℤ[X]), m ≠ 0 ∧ m • aeval T h y = aeval T (h * P) w := by
  obtain ⟨m, Q, hm, hQ⟩ := hcyc
  obtain ⟨k, hk⟩ := hh
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hf : h*k ≠ 0)
  have hz : aeval T (Q*k) w = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply, ← hQ, map_zsmul, ← Module.End.mul_apply,
      ← map_mul, mul_comm k, ← hk, hy, zsmul_zero]
  have hdiv := hw _ hz
  rw [hk] at hdiv
  obtain ⟨P, hp⟩ := (mul_dvd_mul_iff_right hk0).mp hdiv
  exact ⟨m, P, hm, hp ▸ hQ⟩

private theorem cancel_constant (hf : f.Monic) {m : ℤ} (hm : m ≠ 0)
    {p : ℤ[X]} (hd : f ∣ C m * p) : f ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd hf, C_mul', smul_modByMonic] at hd
  rw [← modByMonic_eq_zero_iff_dvd hf]
  rw [← C_mul'] at hd
  exact (mul_eq_zero.mp hd).resolve_left (C_ne_zero.mpr hm)

private theorem row_relation (hD : IsDifference T f L D)
    (hw : aeval T f w = 0) (hy : aeval T f y = 0)
    {m : ℤ} {P : ℤ[X]} (hs : m • aeval T h y = aeval T (h * P) w) :
    f ∣ C m * h * D y - h * P * D w := by
  obtain ⟨r, hr⟩ := hD.intertwine y hy h
  obtain ⟨s, hsj⟩ := hD.intertwine w hw (h * P)
  have he := congrArg D hs
  rw [map_zsmul, ← C_mul'] at he
  refine ⟨s - C m * r, ?_⟩
  linear_combination he - C m * hr + hsj

private theorem wedge_generator (hf : f.Monic) (hh : h ∣ f)
    (hD : IsDifference T f L D) (hE : IsDifference T f L' E)
    (hw : ∀ P : ℤ[X], aeval T P w = 0 ↔ f ∣ P)
    (hy : aeval T f y = 0) (hcyc : InCycle T h w y) :
    f ∣ h * (D y * E w - E y * D w) := by
  obtain ⟨m,P,hm,hs⟩ := hcyc.split hh hf.ne_zero (fun P => (hw P).mp) hy
  have hw' := (hw f).mpr (dvd_refl f)
  obtain ⟨r,hr⟩ := row_relation hD hw' hy hs
  obtain ⟨s,ht⟩ := row_relation hE hw' hy hs
  apply cancel_constant hf hm
  refine ⟨r * E w - s * D w, ?_⟩
  linear_combination E w * hr - D w * ht

/-- A maximal cyclic generator and a quotient annihilator control every
two-row minor of the divided difference. -/
theorem wedge_dvd (hf : f.Monic) (hh : h ∣ f)
    (hD : IsDifference T f L D) (hE : IsDifference T f L' E)
    (hw : ∀ P : ℤ[X], aeval T P w = 0 ↔ f ∣ P)
    (hy : aeval T f y = 0) (hz : aeval T f z = 0)
    (hcy : InCycle T h w y) (hcz : InCycle T h w z) :
    f ∣ h * (D y * E z - E y * D z) := by
  obtain ⟨m,P,hm,hs⟩ := hcz.split hh hf.ne_zero (fun P => (hw P).mp) hz
  have hw' := (hw f).mpr (dvd_refl f)
  obtain ⟨r,hr⟩ := row_relation hD hw' hz hs
  obtain ⟨s,ht⟩ := row_relation hE hw' hz hs
  obtain ⟨u,hu⟩ := wedge_generator hf hh hD hE hw hy hcy
  apply cancel_constant hf hm
  refine ⟨D y * s - E y * r + P * u, ?_⟩
  linear_combination D y * ht - E y * hr + P * hu

end ATG.Second
