module

public import ATG.SecondCompat.Rank
public import ATG.SecondCyclic
public import ATG.Second.MatrixData

@[expose] public section

/-! # Passing from rational cyclic data to real matrix data -/

namespace ATG.Second.Compat
open Matrix Module Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quotient by the left kernel hyperplane is the scalar −d. -/
theorem quotient_charpoly (d : ℤ) (A : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0)
    (hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin) :
    ((W v).mapQ (W v) (A.map (algebraMap ℤ ℚ)).mulVecLin hP).charpoly = X - C (-(d:ℚ)) := by
  let T := (A.map (algebraMap ℤ ℚ)).mulVecLin
  have hd : finrank ℚ ((ι → ℚ) ⧸ W v) = 1 := by
    have hx := (W v).finrank_quotient_add_finrank
    rw [finrank_pi] at hx
    have hy := codim_one u v hc
    omega
  have he : (W v).mapQ (W v) T hP = 0 - (d : ℚ) • 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (W v).mkQ_surjective x
    rw [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.smul_apply, Module.End.one_apply,
      zero_sub, ← map_smul, ← map_neg]
    change (W v).mkQ (T y) = (W v).mkQ (-((d:ℚ) • y))
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    change (fun i => (v i : ℚ)) ⬝ᵥ (T y - -((d:ℚ) • y)) = 0
    rw [sub_neg_eq_add,dotProduct_add, dotProduct_smul, smul_eq_mul,
      left_eigen d A v hl, neg_mul, neg_add_cancel]
  rw [he, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, hd, pow_one, X_comp,
    map_neg, sub_neg_eq_add]

/-- The integral characteristic polynomial splits off the exceptional eigenline. -/
theorem characteristic (d : ℤ) (A : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1:Matrix ι ι ℤ) + A) = 0)
    (hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin)
    {g h D : ℤ[X]}
    (data : CyclicData ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict (p := W v) (q := W v) hP)
      g h D) : A.charpoly = (X-C (-d)) * (g*D) := by
  apply Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_mulVecLin,
    charpoly_restrict_mapQ _ (W v) hP, quotient_charpoly d A u v hc hl hP,
    Polynomial.map_mul, data.charpoly, Polynomial.map_sub, map_X, map_C]
  simp only [map_neg, show (algebraMap ℤ ℚ) d = (d : ℚ) from rfl]
  rw [mul_comm]

/-- No real cyclic-space hypotheses are needed for rank or nullity. -/
theorem matrixData (b : ℕ) (A : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* ((2:ℤ)^b • (1:Matrix ι ι ℤ) + A) = 0)
    (hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin)
    {g h D : ℤ[X]}
    (data : CyclicData ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict (p := W v) (q := W v) hP)
      g h D) : MatrixCyclicData A b g h D := by
  refine ⟨data.g_monic,data.h_monic,data.D_monic,characteristic _ A u v hc hl hP data,
    data.h_dvd_g,?_,?_⟩
  · rw [← rank_restricted ((2:ℤ)^b) (by positivity) A u v hc hl hP]
    exact data.degree
  · intro l f _ _ he
    rw [nullity_restricted ((2:ℤ)^b) (by positivity) A v hl hP]
    exact data.nullity _ _ he

end ATG.Second.Compat
