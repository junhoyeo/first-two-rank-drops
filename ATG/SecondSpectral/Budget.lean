module

public import ATG.SecondSpectral
public import ATG.SecondSpectral.Cyclic
public import ATG.SecondSpectral.Lattice
public import ATG.SecondBlock.Contractive
public import ATG.SchurBound
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

@[expose] public section

/-!
# The main spectral estimate for an integral error matrix

The hypotheses are arithmetic data of the kernel pair and the minimal
polynomial of the complementary block. All spectral and limiting steps are
derived here, including the singular case of the cyclic restriction.
-/

namespace ATG.Second.Block

open Module Polynomial Matrix

private theorem det_of_integral_charpoly {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (g : ℤ[X]) (hT : T.charpoly = g.map (Int.castRingHom ℝ))
    (hg : g.eval 0 ≠ 0) : 1 ≤ T.det^2 := by
  rw [LinearMap.det_eq_sign_charpoly_coeff, hT, coeff_map, coeff_zero_eq_eval_zero,
    mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  have hi : (1 : ℤ) ≤ (g.eval 0)^2 := by nlinarith [sq_pos_of_ne_zero hg]
  change (1 : ℝ) ≤ (↑(g.eval 0) : ℝ)^2
  exact_mod_cast hi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem projection_vector {u : ι → ℤ} (hu : u ≠ 0) :
    projection (unit u) (vector u) = 0 := by
  have hv : vector u = ‖vector u‖ • unit u := by
    rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (vector_ne hu)), one_smul]
  rw [hv, map_smul, projection_self, smul_zero]

/-- The spectral budget, for a kernel pair and an integral polynomial
whose real image is the minimal polynomial of the compression. -/
theorem integral_spectral_budget (A : Matrix ι ι ℤ) {b : ℕ} {u v : ι → ℤ}
    (hu : ∃ a, u ⬝ᵥ a = 1) (hv : ∃ a, v ⬝ᵥ a = 1) (hc : v ⬝ᵥ u ≠ 0)
    (hk : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*((2 : ℤ)^b)^2)
    (g : ℤ[X]) (hg : g.Monic) (hgn : g.eval (-(2 : ℤ)^b) ≠ 0)
    (hmin : minpoly ℝ (R (operator A) (unit u)) = g.map (Int.castRingHom ℝ))
    (hann : ∀ x, v ⬝ᵥ x = 0 → aeval A.mulVecLin g x = 0)
    (hmain : g.eval 0 ≠ 0 ∨
      b + padicValInt 2 (v ⬝ᵥ u) ≤ padicValInt 2 (g.eval (-(2 : ℤ)^b))) :
    let e := unit u
    let B := operator A
    let S := (↑(∑ i, ∑ j, (A i j)^2) : ℝ) - ((2 : ℝ)^b)^2
    let δ := S + 1 - g.natDegree
    (∑ i : Fin (finrank ℝ (H e)), defect (((Y B e).singularValues i)^2)) ≤ δ ∧
      schurCost (R B e).charpoly - schurCost (g.map (Int.castRingHom ℝ)) ≤ δ ∧ 0 ≤ δ := by
  intro e B S δ
  let d := (2 : ℤ)^b
  have hd : d ≠ 0 := by unfold d; positivity
  have hL : (1 : ℝ) ≤ (d : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ d^2 by nlinarith [sq_pos_of_ne_zero hd])
  have hu' : u ≠ 0 := by intro he; simp [he] at hc
  obtain ⟨he, ha, hs, hw, hRY, hY, hR, _⟩ := matrix_data d A u hu' hk hm
  have hS : (↑(∑ i, ∑ j, (A i j)^2) : ℝ) - (d : ℝ)^2 = S := by simp [d, S]
  rw [hS] at hs hY hR
  by_cases hzero : g.natDegree = 0
  · have hg1 : g = 1 := hg.natDegree_eq_zero.mp hzero
    have hr : (1 : Module.End ℝ (H e)) = 0 := by
      have h := minpoly.aeval ℝ (R B e)
      rw [hmin, hg1, Polynomial.map_one, map_one] at h
      exact h
    have : Subsingleton (H e) := ⟨fun x y => by
      have hz (z : H e) : z = 0 := by
        simpa using LinearMap.congr_fun hr z
      rw [hz x, hz y]⟩
    have hB : (∑ i : Fin (finrank ℝ (H e)), defect (((Y B e).singularValues i)^2)) = 0 := by
      simp [finrank_zero_of_subsingleton]
    have hR' := schur_operator (R B e)
    have hY' : (0 : ℝ) ≤ S := hY ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hδ : 0 ≤ δ := by simp [δ, hzero]; linarith
    refine ⟨hB.le.trans hδ, ?_, hδ⟩
    simp [finrank_zero_of_subsingleton] at hR'
    simpa [hg1, schurCost] using (hR'.trans hδ)
  obtain ⟨h, hdeg⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hn : (minpoly ℝ (R B e)).natDegree = h+1 := by
    rw [hmin, hg.natDegree_map, hdeg]
  have hδ : δ = S - h := by simp only [δ, hdeg, Nat.cast_succ]; ring
  rw [hδ]
  refine spectral_defect_of_maps (Y B e) (R B e) hL hs.le hw hRY hY hR ?_
  intro c hc0 hcut
  have hschur (P : Submodule ℝ (H e)) (hi : ∀ x ∈ P, R B e x ∈ P)
      (hdim : finrank ℝ P = h+1)
      (hchar : ((R B e).restrict hi).charpoly = minpoly ℝ (R B e)) :
      schurCost (R B e).charpoly - schurCost (g.map (Int.castRingHom ℝ)) +
        (∑ i : Fin (h+1), (((R B e).restrict hi).singularValues i)^2) ≤ S - w B e := by
    have hy := schur_exterior (R B e) P ((R B e).restrict hi) hdim (fun _ => rfl)
    rw [hchar, hmin] at hy
    exact hy.trans_eq hR
  by_cases h0 : g.eval 0 ≠ 0
  · obtain ⟨x, hx⟩ := (dense_maximal_vector (R B e)).nonempty
    obtain ⟨P, hi, _, hdim, hchar⟩ := maximal_cyclic_restriction _ x hx hn (Nat.succ_pos _)
    exact ⟨P, (R B e).restrict hi, hdim, fun _ => rfl, hschur P hi hdim hchar,
      Or.inl (det_of_integral_charpoly _ g (hchar.trans hmin) h0)⟩
  have hval := hmain.resolve_left h0
  obtain ⟨p, hp⟩ := X_dvd_iff.mpr (show g.coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]; exact not_not.mp h0)
  have heig : A.mulVecLin u = (-d) • u := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hk
  rw [hp] at hann hgn hval
  have hdvd := pairing_dvd_divX A.mulVecLin hu hv heig p hgn hann hval
  have hmp : minpoly ℝ (R B e) = X * p.map (Int.castRingHom ℝ) := by
    rw [hmin, hp, Polynomial.map_mul, Polynomial.map_X]
  have hx := lattice_quotient_cut A hd heig hc e he ha (projection_vector hu')
    p hann hdvd hmp hc0 hcut
  obtain ⟨P, hi, x, hdim, hchar, hunit, hx'⟩ :=
    cyclic_unit_witness (R B e) (p.map (Int.castRingHom ℝ)) hn (Nat.succ_pos _) hx
  exact ⟨P, (R B e).restrict hi, hdim, fun _ => rfl, hschur P hi hdim hchar,
    Or.inr ⟨_, x, hchar.trans hmp, hunit, hx'⟩⟩

/-- The zero-defect endpoint of the spectral estimate. All complex roots
of the complementary minimal polynomial have modulus at most one. -/
theorem roots_of_zero_defect {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E) (e : E) (g : ℤ[X])
    (hmin : minpoly ℝ (R B e) = g.map (Int.castRingHom ℝ))
    (hz : (∑ i : Fin (finrank ℝ (H e)), defect (((Y B e).singularValues i)^2)) ≤ 0) :
    ∀ i, ‖rootsAt g i‖ ≤ 1 := by
  have hcontract (x : H e) : ‖R B e x‖ ≤ ‖x‖ := by
    have h0 : ((Y B e).singularValues 0)^2 ≤ 1 := by
      by_cases hd : 0 < finrank ℝ (H e)
      · exact contraction_of_zero_defect _ hz ⟨0, hd⟩
      rw [(Y B e).singularValues_of_finrank_le (not_lt.mp hd)]
      norm_num
    exact (norm_R_le B e x).trans (norm_le_of_singular_zero _ h0 x)
  intro i
  apply root_norm_le_one (R B e) hcontract
  have hm : rootsAt g i ∈ (g.map (Int.castRingHom ℂ)).roots := by
    have hh : rootsAt g i ∈ factors g := List.getElem_mem _
    simpa [factors] using hh
  have hdiv := Polynomial.map_dvd (algebraMap ℝ ℂ) (R B e).minpoly_dvd_charpoly
  rw [hmin, Polynomial.map_map, show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) =
    Int.castRingHom ℂ by ext; simp] at hdiv
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (isRoot_of_mem_roots hm)).trans hdiv)

end ATG.Second.Block
