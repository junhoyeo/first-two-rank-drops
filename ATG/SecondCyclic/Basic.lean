module

public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.AnnihilatingPolynomial
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-! A maximal cyclic vector and its invariant subspace, over any field. -/

namespace ATG.Second
open Polynomial Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem intertwine_aeval (T : End K V) (S : End K W) (f : V →ₗ[K] W)
    (hf : ∀ x, f (T x) = S (f x)) (q : K[X]) (x : V) :
    f (aeval T q x) = aeval S q (f x) := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul (aeval T), map_mul (aeval S), aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, hf, ih]

variable [FiniteDimensional K V]

/-- The annihilator of a single vector can be taken equal to that of the
entire module. This is the module-over-a-PID step. -/
theorem maximal_cyclic_vector (T : End K V) :
    ∃ x : V, ∀ q : K[X], aeval T q x = 0 ↔ minpoly K T ∣ q := by
  obtain ⟨x,hx⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (AEval' T)
  obtain ⟨x,rfl⟩ := (AEval'.of _).surjective x
  rw [← Polynomial.span_minpoly_eq_annihilator] at hx
  refine ⟨x, fun q => ?_⟩
  rw [← Ideal.mem_span_singleton, ← hx, LinearMap.mem_ker, toSpanSingleton_apply]
  rfl

/-- The orbit map is linear in the polynomial argument. -/
noncomputable def orbitEval (T : End K V) (x : V) : K[X] →ₗ[K] V where
  toFun q := aeval T q x
  map_add' p q := by simp
  map_smul' a q := by simp

omit [FiniteDimensional K V] in
theorem orbitEval_dim (T : End K V) (x : V)
    (hx : ∀ q : K[X], aeval T q x = 0 ↔ minpoly K T ∣ q) :
    finrank K (LinearMap.range (orbitEval T x)) = (minpoly K T).natDegree := by
  let I := Ideal.span ({minpoly K T} : Set K[X])
  have he : LinearMap.ker (orbitEval T x) = I.restrictScalars K := by
    ext q
    change aeval T q x = 0 ↔ q ∈ Ideal.span ({minpoly K T} : Set K[X])
    rw [hx, Ideal.mem_span_singleton]
  rw [← (orbitEval T x).quotKerEquivRange.finrank_eq, he]
  exact finrank_quotient_span_eq_natDegree

theorem cyclic_of_vector (T : End K V) (x : V)
    (hx : ∀ q : K[X], aeval T q x = 0 ↔ minpoly K T ∣ q) :
    ∃ (P : Submodule K V) (h : P ≤ P.comap T),
      (T.restrict h).charpoly = minpoly K T ∧
      finrank K P = (minpoly K T).natDegree ∧ x ∈ P ∧
      ∀ y ∈ P, ∃ q : K[X], aeval T q x = y := by
  let P := LinearMap.range (orbitEval T x)
  have hp : P ≤ P.comap T := by
    rintro _ ⟨q,rfl⟩
    refine ⟨X*q, ?_⟩
    change aeval T (X*q) x = T (aeval T q x)
    rw [map_mul, aeval_X, Module.End.mul_apply]
  have hm : x ∈ P := ⟨1, by change aeval T (1 : K[X]) x = x; simp⟩
  have hdim : finrank K P = (minpoly K T).natDegree := orbitEval_dim T x hx
  refine ⟨P,hp,?_,hdim,hm,fun _ ⟨q,hq⟩ => ⟨q,hq⟩⟩
  have hd : minpoly K T ∣ (T.restrict hp).charpoly := by
    apply (hx _).mp
    have h := intertwine_aeval (T.restrict hp) T P.subtype (fun _ => rfl)
      (T.restrict hp).charpoly ⟨x,hm⟩
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at h
    exact h.symm
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral T))
    (T.restrict hp).charpoly_monic hd (by rw [LinearMap.charpoly_natDegree, hdim])

theorem exists_cyclic (T : End K V) :
    ∃ (P : Submodule K V) (h : P ≤ P.comap T),
      (T.restrict h).charpoly = minpoly K T ∧ finrank K P = (minpoly K T).natDegree ∧
      ∃ x : V, (∀ q : K[X], aeval T q x = 0 ↔ minpoly K T ∣ q) ∧ x ∈ P ∧
        ∀ y ∈ P, ∃ q : K[X], aeval T q x = y := by
  obtain ⟨x,hx⟩ := maximal_cyclic_vector T
  obtain ⟨P,h,hc,hd,hm,hr⟩ := cyclic_of_vector T x hx
  exact ⟨P,h,hc,hd,x,hx,hm,hr⟩

end ATG.Second
