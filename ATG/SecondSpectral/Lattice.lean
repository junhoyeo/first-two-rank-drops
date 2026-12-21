module

public import ATG.Second.Projection
public import ATG.SecondCyclic.Basic
public import ATG.SecondBlock

@[expose] public section

/-!
# From the integral correction to a large quotient vector

The corrected polynomial applied to a coordinate vector is a lattice
point. It is killed by the original matrix, so restoring the deleted row
costs at most a factor `1 + w/d²` in its squared norm.
-/

noncomputable section

namespace ATG.Second.Block

open Module LinearMap Polynomial Matrix
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A kernel vector cannot have a large component along the omitted line
unless the omitted row has correspondingly large energy. -/
theorem kernel_projection_bound (A : E →ₗ[ℝ] E) {e : E} {d : ℝ}
    (he : ‖e‖ = 1) (ha : A e = (-d) • e) (hd : d ≠ 0) {y : E} (hy : A y = 0) :
    ‖y‖^2 ≤ (1 + w A e / d^2) * ‖projection e y‖^2 := by
  have hY : Y A e (projection e y) = (d * ⟪e,y⟫) • e := by
    change A (projection e y) = _
    rw [projection_eq he, map_sub, map_smul, hy, ha, neg_smul, smul_neg, zero_sub,
      neg_neg, mul_smul, smul_comm]
  have h := real_inner_mul_inner_self_le ((Y A e).adjoint e) (projection e y)
  rw [← sq, LinearMap.adjoint_inner_left, hY, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_pow,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hc : ⟪e,y⟫^2 ≤ w A e / d^2 * ‖projection e y‖^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hd), mul_comm]
    exact h
  rw [projection_sq he y, add_mul, one_mul, add_comm]
  exact add_le_add_right hc _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem lattice_zero : vector (0 : ι → ℤ) = 0 := by
  ext i
  simp [vector]

omit [Fintype ι] [DecidableEq ι] in
theorem lattice_smul (a : ℤ) (x : ι → ℤ) : vector (a • x) = (a : ℝ) • vector x := by
  ext i
  simp [vector]

omit [Fintype ι] [DecidableEq ι] in
theorem lattice_sub (x y : ι → ℤ) : vector (x - y) = vector x - vector y := by
  ext i
  simp [vector]

omit [Fintype ι] [DecidableEq ι] in
theorem lattice_add (x y : ι → ℤ) : vector (x + y) = vector x + vector y := by
  ext i
  simp [vector]

omit [DecidableEq ι] in
theorem lattice_norm (x : ι → ℤ) (hx : x ≠ 0) : 1 ≤ ‖vector x‖^2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rw [EuclideanSpace.real_norm_sq_eq]
  have hh : (1 : ℤ) ≤ (x i)^2 := by nlinarith [sq_pos_of_ne_zero hi]
  have hh' : (1 : ℝ) ≤ (vector x i)^2 := by
    change (1 : ℝ) ≤ (x i : ℝ)^2
    exact_mod_cast hh
  exact hh'.trans (Finset.single_le_sum (f := fun j => (vector x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem lattice_mul (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    vector (A.mulVecLin x) = operator A (vector x) := by
  exact (operator_vector A x).symm

theorem lattice_aeval (A : Matrix ι ι ℤ) (x : ι → ℤ) (p : ℤ[X]) :
    vector (aeval A.mulVecLin p x) =
      aeval (operator A) (p.map (Int.castRingHom ℝ)) (vector x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, aeval_C, aeval_C]
    exact lattice_smul a x
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      lattice_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, Module.End.mul_apply,
      Polynomial.map_mul, Polynomial.map_X, map_mul (aeval (operator A)), aeval_X, Module.End.mul_apply,
      lattice_mul, ih]

omit [Fintype ι] in
theorem lattice_single (i : ι) :
    vector (Pi.single i (1 : ℤ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [vector, Pi.single_apply, h]

private theorem nonzero_projected_column (e : EuclideanSpace ℝ ι) (T : H e →ₗ[ℝ] H e)
    (hT : T ≠ 0) : ∃ i : ι, T (projection e (vector (Pi.single i (1 : ℤ)))) ≠ 0 := by
  by_contra! h
  have hz : T ∘ₗ projection e = 0 := by
    apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
    intro i
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      lattice_single, LinearMap.comp_apply, LinearMap.zero_apply] using h i
  apply hT
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hz (x : EuclideanSpace ℝ ι)
  rw [LinearMap.comp_apply, projection_coe, LinearMap.zero_apply] at he
  exact he

/-- If `X * p` is the minimal polynomial on the complementary space,
then `p` is nonzero there. -/
private theorem quotient_nonzero {R : E →ₗ[ℝ] E} {p : ℝ[X]}
    (h : minpoly ℝ R = X * p) : aeval R p ≠ 0 := by
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact (minpoly.monic R.isIntegral).ne_zero h
  intro hz
  have he := natDegree_le_of_dvd (minpoly.dvd ℝ R hz) hp
  rw [h, natDegree_X_mul hp] at he
  omega

/-- Integral correction produces a strict quotient-vector cut in the real
compression, with no assumptions on its singular values. -/
theorem lattice_quotient_cut (A : Matrix ι ι ℤ) {u v : ι → ℤ}
    {d : ℤ} (hd : d ≠ 0) (heu : A.mulVecLin u = (-d) • u)
    (hc : v ⬝ᵥ u ≠ 0) (e : EuclideanSpace ℝ ι) (he : ‖e‖ = 1)
    (ha : operator A e = (-(d : ℝ)) • e) (hu : projection e (vector u) = 0)
    (p : ℤ[X]) (hg : ∀ x, v ⬝ᵥ x = 0 → aeval A.mulVecLin (X*p) x = 0)
    (hdiv : v ⬝ᵥ u ∣ p.eval (-d))
    (hmin : minpoly ℝ (R (operator A) e) = X * p.map (Int.castRingHom ℝ))
    {c : ℝ} (hc0 : 0 < c) (hcut : c < (1 + w (operator A) e / (d : ℝ)^2)⁻¹) :
    ∃ x : H e, c * ‖x‖^2 < ‖aeval (R (operator A) e) (p.map (Int.castRingHom ℝ)) x‖^2 := by
  let q := p.map (Int.castRingHom ℝ)
  let B := operator A
  obtain ⟨i, hi⟩ := nonzero_projected_column e (aeval (R B e) q) (quotient_nonzero hmin)
  let x : ι → ℤ := Pi.single i 1
  let z := projection e (vector x)
  obtain ⟨y, hy, a, hya⟩ := integral_projection A.mulVecLin heu hc p hg hdiv x
  have hpy : projection e (vector y) = aeval (R B e) q z := by
    rw [hya, lattice_sub, lattice_smul, lattice_aeval, map_sub, map_smul, hu, smul_zero, sub_zero]
    exact intertwine_aeval B (R B e) (projection e) (proj_intertwine B he ha) q (vector x)
  have hny : y ≠ 0 := by
    intro hz
    rw [hz, lattice_zero, map_zero] at hpy
    exact hi hpy.symm
  have hBy : B (vector y) = 0 := by
    rw [show B = operator A from rfl, ← lattice_mul, hy, lattice_zero]
  have henergy := (lattice_norm y hny).trans
    (kernel_projection_bound B he ha (Int.cast_ne_zero.mpr hd) hBy)
  rw [hpy] at henergy
  have hpos : 0 < 1 + w B e / (d : ℝ)^2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (w_nonneg _ _) (sq_nonneg _))
  have hnorm : ‖z‖ ≤ 1 := by
    have hn : ‖vector x‖ = 1 := by simp [x, lattice_single]
    exact (norm_projection_le e (vector x)).trans_eq hn
  refine ⟨z, ?_⟩
  calc
    _ ≤ c := mul_le_of_le_one_right hc0.le (by nlinarith [norm_nonneg z])
    _ < (1 + w B e / (d : ℝ)^2)⁻¹ := hcut
    _ ≤ _ := by rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]; exact henergy

end ATG.Second.Block
