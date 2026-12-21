module

public import ATG.SecondCyclic.Quotient

@[expose] public section

/-! Integral data of a maximal cyclic subspace and its quotient. -/

namespace ATG.Second
open Polynomial Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The two largest cyclic polynomials and the residual characteristic
polynomial. The vector-generation field records the denominator certificate
over the rationals; it is suitable for clearing denominators separately. -/
structure CyclicData (T : Module.End ℚ V) (g h D : ℤ[X]) : Prop where
  g_monic : g.Monic
  h_monic : h.Monic
  D_monic : D.Monic
  g_minpoly : g.map (algebraMap ℤ ℚ) = minpoly ℚ T
  charpoly : (g * D).map (algebraMap ℤ ℚ) = T.charpoly
  h_dvd_D : h ∣ D
  h_dvd_g : h ∣ g
  cycle : ∃ x : V, (∀ q : ℚ[X], aeval T q x = 0 ↔ g.map (algebraMap ℤ ℚ) ∣ q) ∧
    ∀ y : V, ∃ q : ℚ[X], aeval T q x = aeval T (h.map (algebraMap ℤ ℚ)) y
  degree : g.natDegree + h.natDegree ≤ finrank ℚ (LinearMap.range T) + 2
  nullity : ∀ (l : ℕ) (f : ℤ[X]), D = X^l * f →
    finrank ℚ (LinearMap.ker (T - 1)) ≤ (if g.eval 1 = 0 then 1 else 0) + f.natDegree
  quotient : ∃ (P : Submodule ℚ V) (hP : P ≤ P.comap T),
    (T.restrict hP).charpoly = minpoly ℚ T ∧
    D.map (algebraMap ℤ ℚ) = (P.mapQ P T hP).charpoly ∧
    h.map (algebraMap ℤ ℚ) = minpoly ℚ (P.mapQ P T hP)

end ATG.Second
