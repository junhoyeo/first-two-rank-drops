module

public import ATG.SecondCyclic.Data
public import ATG.SecondCyclic.Nullity
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Two integral cyclic polynomials of a rational endomorphism

Take a maximal cyclic submodule for the first polynomial, then take the
minimal polynomial of the induced quotient. Descent to the integers follows
from Gauss's lemma. All multiplicities are retained in the residual factor.
-/

namespace ATG.Second
open Polynomial Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem descend_monic {F : ℤ[X]} (hf : F.Monic) {g : ℚ[X]} (hg : g.Monic)
    (hd : g ∣ F.map (algebraMap ℤ ℚ)) :
    ∃ G : ℤ[X], G.Monic ∧ G.map (algebraMap ℤ ℚ) = g := by
  obtain ⟨G,hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf hd
  rw [hg.leadingCoeff, C_1, mul_one] at hG
  exact ⟨G, monic_of_injective (IsFractionRing.injective ℤ ℚ) (hG.symm ▸ hg), hG⟩

theorem exists_cyclicData (T : Module.End ℚ V) (F : ℤ[X]) (hf : F.Monic)
    (he : F.map (algebraMap ℤ ℚ) = T.charpoly) :
    ∃ g h D : ℤ[X], F = g * D ∧ CyclicData T g h D := by
  obtain ⟨P,hP,hc,hdim,x,hx,hm,hr⟩ := exists_cyclic T
  let Q := P.mapQ P T hP
  have hchar : T.charpoly = minpoly ℚ T * Q.charpoly := by
    rw [charpoly_restrict_mapQ T P hP, hc]
  have hT := minpoly.monic (LinearMap.isIntegral T)
  have hQ := minpoly.monic (LinearMap.isIntegral Q)
  obtain ⟨g,hg,hg'⟩ := descend_monic hf hT
    (by rw [he]; exact LinearMap.minpoly_dvd_charpoly T)
  obtain ⟨D,hD,hD'⟩ := descend_monic hf (LinearMap.charpoly_monic Q)
    (by rw [he,hchar]; exact dvd_mul_left _ _)
  have hQQ : minpoly ℚ Q ∣ D.map (algebraMap ℤ ℚ) := by
    rw [hD']
    exact LinearMap.minpoly_dvd_charpoly Q
  obtain ⟨h,hh,hh'⟩ := descend_monic hD hQ hQQ
  have hgD : F = g * D := by
    apply Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
    rw [he, Polynomial.map_mul, hg', hD', hchar]
  have hdiv : h ∣ g := by
    apply hg.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ) hh
    rw [hh',hg']
    exact quotient_minpoly_dvd T P hP
  refine ⟨g,h,D,hgD,hg,hh,hD,hg',hgD ▸ he,?_,hdiv,?_,?_,?_,P,hP,hc,hD',hh'⟩
  · apply hD.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ) hh
    rwa [hh']
  · rw [hg',hh']
    exact ⟨x,hx,fun y => hr _ (quotient_minpoly_mem T P hP y)⟩
  · rw [← hg.natDegree_map (algebraMap ℤ ℚ), ← hh.natDegree_map (algebraMap ℤ ℚ), hg', hh']
    exact degree_pair_bound T P hP x hx hm
  · intro l f hd
    have hlim : (T.restrict hP).charpoly = minpoly ℚ (T.restrict hP) := by
      rw [hc]
      have he' : minpoly ℚ T ∣ minpoly ℚ (T.restrict hP) := by
        apply (hx _).mp
        have h := intertwine_aeval (T.restrict hP) T P.subtype (fun _ => rfl)
          (minpoly ℚ (T.restrict hP)) ⟨x,hm⟩
        rw [minpoly.aeval, LinearMap.zero_apply, map_zero] at h
        exact h.symm
      have he'' := LinearMap.minpoly_dvd_charpoly (T.restrict hP)
      rw [hc] at he''
      exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral _))
        hT he'' (natDegree_le_of_dvd he' (minpoly.ne_zero (LinearMap.isIntegral _)))
    have hp := cyclic_nullity_le (T.restrict hP) hlim
    have hv : (g.map (algebraMap ℤ ℚ)).eval 1 = (↑(g.eval 1) : ℚ) := by
      simp
    simp only [hc, ← hg', hv, Int.cast_eq_zero] at hp
    have hq : Q.charpoly = X^l * f.map (algebraMap ℤ ℚ) := by
      rw [← hD',hd,Polynomial.map_mul,Polynomial.map_pow,map_X]
    have hq' := quotient_nullity_le Q l _ hq
    exact (flag_nullity T P hP).trans (Nat.add_le_add hp (hq'.trans natDegree_map_le))

theorem exists_cyclicData_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (P : Submodule ℚ (ι → ℚ))
    (hP : P ≤ P.comap (A.map (algebraMap ℤ ℚ)).mulVecLin) :
    ∃ g h D : ℤ[X], g * D ∣ A.charpoly ∧
      CyclicData ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict hP) g h D := by
  let T := (A.map (algebraMap ℤ ℚ)).mulVecLin
  have hd : (T.restrict hP).charpoly ∣ A.charpoly.map (algebraMap ℤ ℚ) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_mulVecLin,
      charpoly_restrict_mapQ T P hP]
    exact dvd_mul_right _ _
  obtain ⟨F,hF,he⟩ := descend_monic A.charpoly_monic (T.restrict hP).charpoly_monic hd
  obtain ⟨g,h,D,hgD,data⟩ := exists_cyclicData (T.restrict hP) F hF he
  refine ⟨g,h,D,?_,data⟩
  rw [← hgD]
  apply A.charpoly_monic.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ) hF
  rwa [he]

end ATG.Second
