module

public import ATG.SecondCyclic.Quotient
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section

/-! Bounding the fixed subspace of a linear map using the maximal cyclic flag. -/

namespace ATG.Second

open Polynomial Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem nullity_one_le_root (T : End K V) :
    finrank K (LinearMap.ker (T - 1)) ≤ T.charpoly.rootMultiplicity 1 := by
  have h := LinearMap.finrank_eigenspace_le T 1
  rw [Module.End.eigenspace_def, one_smul] at h
  exact h

/-- On a maximal cyclic piece the fixed subspace is at most one-dimensional. -/
theorem cyclic_nullity_le (T : End K V) [DecidableEq K]
    (hT : T.charpoly = minpoly K T) :
    finrank K (LinearMap.ker (T - 1)) ≤
      (if T.charpoly.eval 1 = 0 then 1 else 0) := by
  split
  · let P := LinearMap.range (T - 1)
    have h : P ≤ P.comap T := by
      rintro _ ⟨x,rfl⟩
      refine ⟨T x, ?_⟩
      simp
    have hd : minpoly K T ∣ (T.restrict h).charpoly * (X-1) := by
      apply minpoly.dvd
      apply LinearMap.ext
      intro x
      rw [map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply]
      have hh := intertwine_aeval (T.restrict h) T P.subtype (fun _ => rfl)
        (T.restrict h).charpoly ⟨(T-1) x, LinearMap.mem_range_self _ _⟩
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at hh
      exact hh.symm
    have hn := (T.restrict h).charpoly_monic.ne_zero
    have hd' : Monic (X - 1 : K[X]) := by simpa using monic_X_sub_C (1 : K)
    have hs := natDegree_le_of_dvd hd (mul_ne_zero hn hd'.ne_zero)
    rw [← hT, LinearMap.charpoly_natDegree, natDegree_mul hn hd'.ne_zero,
      LinearMap.charpoly_natDegree, show (X - 1 : K[X]).natDegree = 1 by
        simpa using natDegree_X_sub_C (1 : K)] at hs
    change finrank K V ≤ finrank K (LinearMap.range (T - 1)) + 1 at hs
    have hh := (T - 1).finrank_range_add_finrank_ker
    omega
  · rename_i he
    exact (nullity_one_le_root T).trans_eq (rootMultiplicity_eq_zero he)

theorem quotient_nullity_le (T : End K V) (l : ℕ) (f : K[X])
    (he : T.charpoly = X^l * f) :
    finrank K (LinearMap.ker (T - 1)) ≤ f.natDegree := by
  have hn := T.charpoly_monic.ne_zero
  rw [he] at hn
  have h := nullity_one_le_root T
  have hx : ¬ IsRoot (X^l : K[X]) 1 := by simp [Polynomial.IsRoot]
  rw [he, rootMultiplicity_mul hn, rootMultiplicity_eq_zero hx, zero_add] at h
  have hf := natDegree_le_of_dvd (pow_rootMultiplicity_dvd f 1) (right_ne_zero_of_mul hn)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hf
  exact h.trans hf

theorem flag_nullity (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T) :
    finrank K (LinearMap.ker (T - 1)) ≤
      finrank K (LinearMap.ker (T.restrict h - 1)) +
      finrank K (LinearMap.ker (P.mapQ P T h - 1)) := by
  have hh : P ≤ P.comap (T - 1) := fun x hx => P.sub_mem (h hx) hx
  have hr : (T - 1).restrict hh = T.restrict h - 1 := rfl
  have hq : P.mapQ P (T - 1) hh = P.mapQ P T h - 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    change P.mkQ (T y - y) = P.mkQ (T y) - P.mkQ y
    rw [map_sub]
  have hs := range_restrict_quotient_le (T-1) P hh
  rw [hr,hq] at hs
  have h1 := (T.restrict h - 1).finrank_range_add_finrank_ker
  have h2 := (P.mapQ P T h - 1).finrank_range_add_finrank_ker
  have h3 := (T - 1).finrank_range_add_finrank_ker
  have h4 := P.finrank_quotient_add_finrank
  omega

end ATG.Second
