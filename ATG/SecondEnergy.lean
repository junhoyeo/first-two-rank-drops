module

public import ATG.Second.Analytic
public import Mathlib.Algebra.Order.Star.Real
public import ATG.SecondEnergy.Product
public import ATG.SecondEnergy.Rayleigh
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Rank and energy of an integral matrix

The nonzero squared singular values have product at least one. Their sum
is the squared Frobenius norm, and their largest member dominates the
squared norm of the image of any unit vector, unless the matrix is zero.
-/

namespace ATG.Second

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem positive_spectrum {r : ℕ} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hr : r = Fintype.card {i // f i ≠ 0})
    (hp : 1 ≤ ∏ i ∈ univ.filter (fun i => f i ≠ 0), f i)
    (z : ℝ) (hz : ∃ i, z ≤ f i) :
    ∃ σ : Fin r → ℝ, (∀ i, 0 < σ i) ∧ 1 ≤ ∏ i, σ i ∧
      (1 < z → ∃ i, z ≤ σ i) ∧ (∑ i, σ i) = ∑ i, f i := by
  let e : {i // f i ≠ 0} ≃ Fin r := Fintype.equivFinOfCardEq hr.symm
  let σ (i : Fin r) := f (e.symm i)
  have hp' := Finset.prod_subtype (p := fun i => f i ≠ 0) (F := inferInstance)
    (univ.filter (fun i => f i ≠ 0)) (fun i => by simp) f
  have hs' := Finset.sum_subtype (p := fun i => f i ≠ 0) (F := inferInstance)
    (univ.filter (fun i => f i ≠ 0)) (fun i => by simp) f
  refine ⟨σ, fun i => (hf _).lt_of_ne (e.symm i).property.symm, ?_, ?_, ?_⟩
  · exact hp.trans_eq (hp'.trans (e.symm.prod_comp (fun i => f i.val)).symm)
  · intro h
    obtain ⟨i, hi⟩ := hz
    have hne : f i ≠ 0 := ((zero_lt_one.trans h).trans_le hi).ne'
    exact ⟨e ⟨i, hne⟩, by simpa [σ] using hi⟩
  · refine (e.symm.sum_comp (fun i => f i.val)).trans (hs'.symm.trans ?_)
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi h
    exact not_not.mp fun hn => h (mem_filter.mpr ⟨hi, hn⟩)

/-- Squared singular data on the rank-sized set of positive directions.
The image bound is stated conditionally so it also covers the zero matrix. -/
theorem integral_spectrum (E : Matrix κ ι ℤ) (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    let B := E.map (fun z => (z : ℝ))
    ∃ σ : Fin B.rank → ℝ, (∀ i, 0 < σ i) ∧ 1 ≤ ∏ i, σ i ∧
      (1 < ∑ i, ((B *ᵥ x) i)^2 → ∃ j, (∑ i, ((B *ᵥ x) i)^2) ≤ σ j) ∧
      (∑ i, σ i) = ∑ i, ∑ j, (E i j : ℝ)^2 := by
  classical
  let B := E.map (Int.castRingHom ℝ)
  let G := Eᵀ * E
  have hg : G.map (Int.castRingHom ℝ) = Bᴴ * B := by
    simp only [G, B, Matrix.map_mul, Matrix.transpose_map,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have h := Matrix.posSemidef_conjTranspose_mul_self B
  let ev := h.isHermitian.eigenvalues
  have hp : 1 ≤ ∏ i ∈ univ.filter (fun i => ev i ≠ 0), ev i := by
    apply nonzero_root_product _ h.eigenvalues_nonneg G.charpoly
    rw [← Matrix.charpoly_map, hg, h.isHermitian.charpoly_eq]
    simp
  have hr : B.rank = Fintype.card {i // ev i ≠ 0} :=
    (Matrix.rank_conjTranspose_mul_self B).symm.trans h.isHermitian.rank_eq_card_non_zero_eigs
  have ht : (∑ i, ev i) = ∑ i, ∑ j, (E i j : ℝ)^2 := by
    have hh : (Bᴴ * B).trace = ∑ i, ev i := h.isHermitian.trace_eq_sum_eigenvalues
    rw [← hh, Matrix.trace_mul_comm, Matrix.trace]
    simp [Matrix.mul_apply, B, sq]
  obtain ⟨σ, hσ, hprod, hmax, hsum⟩ := positive_spectrum ev h.eigenvalues_nonneg hr hp
    _ (gram_rayleigh B x hx)
  exact ⟨σ, hσ, hprod, hmax, hsum.trans ht⟩

/-- The rank and the defect of the image of any unit direction must both
be paid for by the total squared Frobenius norm. -/
theorem integral_rank_defect (E : Matrix κ ι ℤ) (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    let B := E.map (fun z => (z : ℝ))
    (B.rank : ℝ) + defect (∑ i, ((B *ᵥ x) i)^2) ≤ ∑ i, ∑ j, (E i j : ℝ)^2 := by
  obtain ⟨σ, hσ, hprod, hmax, hsum⟩ := integral_spectrum E x hx
  exact (rank_defect σ hσ hprod hmax).trans_eq hsum

/-- The exceptional-case rank estimate, with one direction carrying energy
`d²` removed from both the rank and the total energy. -/
theorem estimate_rank (A : Matrix ι ι ℤ) (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (d S : ℝ) (hd : 1 < d)
    (he : A.map (fun z => (z : ℝ)) *ᵥ x = (-d) • x)
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = S + d^2) :
    ((A.map (fun z => (z : ℝ))).rank : ℝ) - 1 ≤ S + 2 * Real.log d := by
  have h := integral_rank_defect A x hx
  have hsq : ¬ d^2 ≤ 1 := by nlinarith
  dsimp only at h
  rw [he, hS] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, ← Finset.mul_sum, hx, mul_one,
    defect, ite_eq_right hsq, Real.log_pow, Nat.cast_ofNat] at h
  linarith

end ATG.Second
