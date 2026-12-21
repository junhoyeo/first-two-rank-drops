module

public import ATG.MinorLift.Selection
public import ATG.Smith.Basic

@[expose] public section

/-!
# Detecting the binary solution space

Multiplying the selected rows by the adjugate gives the determinant
times the identity on the selected columns. All other columns are also
divisible by that determinant. The cofactor bound supplies an extra
factor two for the right-hand side of the lifted equations.
-/

namespace ATG.MinorLift

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C : Matrix ι ι ℤ} {b q t : ℕ}

private theorem replaced (s : Selected C b q t) (i : Fin s.k) (u : ι) :
    ((2 : ℤ)^b)^s.j ∣
      ((C.submatrix s.r s.c).adjugate * C.submatrix s.r id) i u := by
  let D := C.submatrix s.r s.c
  have he : (D.adjugate * C.submatrix s.r id) i u =
      D.cramer (fun a => C (s.r a) u) i := by
    rw [cramer_eq_adjugate_mulVec, mul_apply, mulVec_apply_eq_sum]
    rfl
  rw [he, cramer_apply]
  let g : Fin s.k → ι := Function.update (⇑s.c) i u
  have hg : D.updateCol i (fun a => C (s.r a) u) = C.submatrix s.r g := by
    ext a j
    by_cases h : j = i
    · subst j; simp [g]
    · simp [g, D, h]
  rw [hg]
  by_cases hi : Function.Injective g
  · exact s.minor ⟨g,hi⟩
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hi
    rw [det_zero_of_column_eq hne (fun k => by simp [hab])]
    exact dvd_zero _

private theorem detect (s : Selected C b q t) (x : ι → ℤ)
    (hx : ∀ i, (2 : ℤ)^(b+q) ∣ (C *ᵥ x) i)
    (ho : ∀ u ∉ Set.range s.c, (2 : ℤ) ∣ x u) :
    ∀ u, (2 : ℤ) ∣ x u := by
  intro u
  by_cases hu : u ∈ Set.range s.c
  · obtain ⟨i,rfl⟩ := hu
    let D := C.submatrix s.r s.c
    let Y := C.submatrix s.r id
    let P := D.adjugate * Y
    let a := ((2 : ℤ)^b)^s.j
    have hdiag (l : Fin s.k) : P i (s.c l) = (Pi.single l D.det : Fin s.k → ℤ) i := by
      have h : P i (s.c l) = D.cramer (fun k => D k l) i := by
        rw [cramer_eq_adjugate_mulVec, mulVec_apply_eq_sum]
        exact Matrix.mul_apply
      rw [h, cramer_row_self _ _ _ (fun _ => rfl)]
    have hp : 2*a ∣ (P *ᵥ x) i := by
      unfold P
      rw [← mulVec_mulVec, mulVec_apply_eq_sum]
      apply Finset.dvd_sum
      intro l _
      have h : (2 : ℤ)^(b+q) ∣ (Y *ᵥ x) l := hx (s.r l)
      exact (s.cofactor i l).trans (mul_dvd_mul_left _ h)
    have hoff : 2*a ∣ ∑ u ∈ univ.erase (s.c i), P i u * x u := by
      apply Finset.dvd_sum
      intro u hu
      by_cases hm : u ∈ Set.range s.c
      · obtain ⟨l, rfl⟩ := hm
        have hli : i ≠ l := by
          intro heq
          exact (Finset.mem_erase.mp hu).1 (congrArg s.c heq.symm)
        rw [hdiag l, Pi.single_eq_of_ne hli, zero_mul]
        exact dvd_zero _
      · rw [mul_comm]
        exact mul_dvd_mul (replaced s i u) (ho u hm)
    rw [mulVec_apply_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ (s.c i)),
      hdiag, Pi.single_eq_same] at hp
    have hdiv : 2 * a ∣ D.det * x (s.c i) := (dvd_add_left hoff).mp hp
    have hval : |D.det| = a := s.value
    rw [mul_comm 2, ← dvd_abs, abs_mul, hval] at hdiv
    have ha : a ≠ 0 := by unfold a; positivity
    exact (dvd_abs _ _).mp ((mul_dvd_mul_iff_left ha).mp hdiv)
  · exact ho u hu

theorem Selected.card_bound (s : Selected C b q t) :
    s.k + smithCount (b+q) C ≤ Fintype.card ι := by
  classical
  let W := smithSpace (b+q) C
  let J := (Set.range s.c)ᶜ
  let f : W →ₗ[ZMod 2] (J → ZMod 2) := {
    toFun := fun v i => v.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    obtain ⟨x,hx,he⟩ := (mem_smithSpace _ _ _).mp v.property
    have ho (u) (hu : u ∉ Set.range s.c) : (2 : ℤ) ∣ x u := by
      have h : (x u : ZMod 2) = 0 := (congrFun he u).trans (congrFun hv ⟨u,hu⟩)
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    apply Subtype.ext
    funext u
    change v.val u = 0
    rw [← he, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using detect s x hx ho u
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  change smithCount (b+q) C ≤ Module.finrank (ZMod 2) (J → ZMod 2) at hle
  rw [Module.finrank_fintype_fun_eq_card, show Fintype.card J =
      Fintype.card ι - Fintype.card (Set.range s.c) from Fintype.card_compl_set _,
    Fintype.card_range s.c, Fintype.card_fin] at hle
  have hk := Fintype.card_le_of_injective s.c s.c.injective
  rw [Fintype.card_fin] at hk
  omega

end ATG.MinorLift
