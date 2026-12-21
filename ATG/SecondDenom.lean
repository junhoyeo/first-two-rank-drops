module

public import ATG.SecondDenom.Clear
public import ATG.SecondCyclic.Data
public import ATG.SecondCompat.Basic

@[expose] public section

/-!
# The two denominator estimates for a singular decoded matrix

The entry point `denominators` uses the actual rational restriction,
the integral primitive kernel pair and the modular solution space. The
proof does not assume the existence of a Smith basis of the hyperplane.
-/

namespace ATG.Second
open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Clear the rational cyclic data inside the original integer coordinates. -/
theorem CyclicData.certificate {A : Matrix ι ι ℤ} {v : ι → ℤ} {f h D : ℤ[X]}
    {hi : Compat.W v ≤ (Compat.W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin}
    (data : CyclicData ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict hi) f h D) :
    CycleCertificate A v f h := by
  let W := Compat.W v
  let S := (A.map (algebraMap ℤ ℚ)).mulVecLin
  let T : Module.End ℚ W := S.restrict hi
  have hT (q : ℚ[X]) (z : W) : W.subtype (aeval T q z) = aeval S q (W.subtype z) :=
    intertwine_aeval T S W.subtype (fun _ => rfl) q z
  obtain ⟨x, hx, hy⟩ := data.cycle
  apply cycle_of_rat A v f h data.g_monic data.h_dvd_g (W.subtype x)
  · intro q
    rw [← hT, ← hx q]
    exact W.subtype_injective.eq_iff' (map_zero W.subtype)
  · intro y hy
    let z : W := ⟨rationalVec y, (Compat.mem_W v y).mpr hy⟩
    change aeval S _ (W.subtype z) = 0
    have hg : f.map (algebraMap ℤ ℚ) = minpoly ℚ T := data.g_minpoly
    rw [← hT, hg]
    have hzero : aeval T (minpoly ℚ T) z = 0 :=
      LinearMap.congr_fun (minpoly.aeval ℚ T) z
    exact (congrArg W.subtype hzero).trans (map_zero W.subtype)
  · intro y hy'
    let z : W := ⟨rationalVec y, (Compat.mem_W v y).mpr hy'⟩
    obtain ⟨q,hq⟩ := hy z
    refine ⟨q, ?_⟩
    change aeval S _ (W.subtype z) = aeval S q (W.subtype x)
    rw [← hT, ← hT, hq]

/-- The cyclic polynomials of a corank-one decoded matrix absorb one
modular factor and, jointly, the additional kernel pairing. -/
theorem denominators (d : ℤ) (A : Matrix ι ι ℤ) (p : ℕ)
    (u v : ι → ℤ) (hu : ∃ a, u ⬝ᵥ a = 1) (hv : ∃ z, v ⬝ᵥ z = 1)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1 : Matrix ι ι ℤ) + A) = 0)
    (hr : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hcount : 2 ≤ smithCount p (d • (1 : Matrix ι ι ℤ) + A))
    (f h D : ℤ[X])
    (data : CyclicData ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict
      (Compat.invariant d A v hl)) f h D) :
    (2 : ℤ)^p ∣ f.eval (-d) ∧ (2 : ℤ)^p * (v ⬝ᵥ u) ∣ f.eval (-d) * h.eval (-d) :=
  denominator_integral d A p u v hu hv hc hl hr hcount f h
    (CyclicData.certificate (A := A) (v := v) data)

end ATG.Second
