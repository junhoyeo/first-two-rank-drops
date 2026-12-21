module

public import ATG.SecondCyclic.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Characteristic, minimal, and rank identities in an invariant flag. -/

namespace ATG.Second
open Polynomial Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Adapt a basis to an invariant subspace. The matrix is block upper
triangular, with the induced quotient map in the second diagonal block. -/
theorem charpoly_restrict_mapQ (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T) :
    T.charpoly = (T.restrict h).charpoly * (P.mapQ P T h).charpoly := by
  classical
  let bP := Module.finBasis K P
  let bQ := Module.finBasis K (V ⧸ P)
  let b := Module.Basis.sumQuot bP bQ
  let A := LinearMap.toMatrix bP bP (T.restrict h)
  let B := Matrix.of fun i j => (b.repr (T (b (Sum.inr j)))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (P.mapQ P T h)
  have he : LinearMap.toMatrix b b T = Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [b, Module.Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply Module.Basis.sumQuot_repr_inl_of_mem
      | inr j => simp [LinearMap.toMatrix_apply, B]
    | inr i =>
      cases j with
      | inl j =>
        have hz : P.mkQ (T (bP j)) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact h (bP j).property
        simp [LinearMap.toMatrix_apply, b, hz]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Module.Basis.sumQuot_inr bP bQ j, P.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix T b, he, Matrix.charpoly_fromBlocks_zero₂₁,
    ← LinearMap.charpoly_toMatrix (T.restrict h) bP,
    ← LinearMap.charpoly_toMatrix (P.mapQ P T h) bQ]

omit [FiniteDimensional K V] in
theorem quotient_aeval (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T)
    (q : K[X]) (x : V) :
    P.mkQ (aeval T q x) = aeval (P.mapQ P T h) q (P.mkQ x) :=
  intertwine_aeval T (P.mapQ P T h) P.mkQ (fun _ => rfl) q x

omit [FiniteDimensional K V] in
theorem quotient_minpoly_mem (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T)
    (x : V) : aeval T (minpoly K (P.mapQ P T h)) x ∈ P := by
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQ _ = 0
  rw [quotient_aeval T P h, minpoly.aeval, LinearMap.zero_apply]

omit [FiniteDimensional K V] in
theorem quotient_minpoly_dvd (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T) :
    minpoly K (P.mapQ P T h) ∣ minpoly K T := by
  apply minpoly.dvd
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := P.mkQ_surjective x
  rw [← quotient_aeval, minpoly.aeval, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

theorem minimal_degree_le_range (T : End K V) :
    (minpoly K T).natDegree ≤ finrank K (LinearMap.range T) + 1 := by
  let P := LinearMap.range T
  have h : P ≤ P.comap T := fun _ _ => LinearMap.mem_range_self _ _
  have hm : minpoly K T ∣ (T.restrict h).charpoly * X := by
    apply minpoly.dvd
    ext x
    rw [map_mul, aeval_X, Module.End.mul_apply]
    have hh := intertwine_aeval (T.restrict h) T P.subtype (fun _ => rfl)
      (T.restrict h).charpoly ⟨T x, LinearMap.mem_range_self _ _⟩
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at hh
    exact hh.symm
  have hn := (T.restrict h).charpoly_monic.ne_zero
  simpa only [natDegree_mul hn X_ne_zero, LinearMap.charpoly_natDegree, natDegree_X] using
    natDegree_le_of_dvd hm (mul_ne_zero hn X_ne_zero)

theorem range_restrict_quotient_le (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T) :
    finrank K (LinearMap.range (T.restrict h)) +
      finrank K (LinearMap.range (P.mapQ P T h)) ≤ finrank K (LinearMap.range T) := by
  let f := P.mkQ.comp (LinearMap.range T).subtype
  have hr : LinearMap.range (P.mapQ P T h) ≤ LinearMap.range f := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    exact ⟨⟨T y, LinearMap.mem_range_self _ _⟩,rfl⟩
  let g := P.subtype.comp (LinearMap.range (T.restrict h)).subtype
  have hg : Function.Injective g :=
    P.injective_subtype.comp (LinearMap.range (T.restrict h)).injective_subtype
  have hg' : LinearMap.range g ≤ (LinearMap.ker f).map (LinearMap.range T).subtype := by
    rintro _ ⟨⟨z,y,hy⟩,rfl⟩
    subst z
    refine ⟨⟨T y, LinearMap.mem_range_self _ _⟩, ?_, rfl⟩
    change P.mkQ (T y) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h y.property
  have hleft := (Submodule.finrank_mono hg').trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj hg] at hleft
  rw [add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono hr) hleft).trans_eq
    f.finrank_range_add_finrank_ker

theorem degree_pair_bound (T : End K V) (P : Submodule K V) (h : P ≤ P.comap T)
    (x : V) (hx : ∀ q : K[X], aeval T q x = 0 ↔ minpoly K T ∣ q) (hm : x ∈ P) :
    (minpoly K T).natDegree + (minpoly K (P.mapQ P T h)).natDegree ≤
      finrank K (LinearMap.range T) + 2 := by
  have hd : minpoly K T ∣ minpoly K (T.restrict h) := by
    apply (hx _).mp
    have he := intertwine_aeval (T.restrict h) T P.subtype (fun _ => rfl)
      (minpoly K (T.restrict h)) ⟨x,hm⟩
    rw [minpoly.aeval, LinearMap.zero_apply, map_zero] at he
    exact he.symm
  have h₁ := (natDegree_le_of_dvd hd (minpoly.ne_zero (LinearMap.isIntegral _))).trans
    (minimal_degree_le_range (T.restrict h))
  have h₂ := minimal_degree_le_range (P.mapQ P T h)
  have h₃ := range_restrict_quotient_le T P h
  omega

end ATG.Second
