module

public import ATG.Second.Analytic
public import ATG.SecondSpectral.Adjugate

@[expose] public section

/-!
# The spectral budget in the second rank-loss argument

For a squared singular value `u`, the price `psi u` agrees with `u` up to one
and with `1 + log u` above one.  The defect is the discarded part.  All
spectra below may be padded by zeros.  The cyclic compression can vary with
the tolerance: no convergence assumption on its individual singular values
is needed.
-/

namespace ATG.Second

open Finset Real

noncomputable def psi (u : ℝ) : ℝ := u - defect u

theorem psi_of_le_one {u : ℝ} (hu : u ≤ 1) : psi u = u := by
  simp [psi, defect, hu]

theorem psi_of_one_le {u : ℝ} (hu : 1 ≤ u) : psi u = 1 + log u := by
  rcases hu.eq_or_lt with rfl | h
  · simp [psi, defect]
  · simp only [psi, defect, ite_eq_right (not_le.mpr h)]
    ring

theorem psi_le_self (u : ℝ) : psi u ≤ u := sub_le_self _ (defect_nonneg u)

theorem psi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ psi u := by
  rcases le_total u 1 with h | h
  · rwa [psi_of_le_one h]
  · rw [psi_of_one_le h]
    exact add_nonneg zero_le_one (log_nonneg h)

theorem log_le_psi {u : ℝ} (hu : 0 < u) : 1 + log u ≤ psi u := by
  rcases le_total u 1 with h | h
  · rw [psi_of_le_one h]
    linarith [log_le_sub_one_of_pos hu]
  · exact (psi_of_one_le h).ge

theorem psi_mono : Monotone psi := by
  intro u v huv
  rcases le_total v 1 with hv | hv
  · exact (psi_le_self u).trans (huv.trans_eq (psi_of_le_one hv).symm)
  rw [psi_of_one_le hv]
  rcases le_total u 1 with hu | hu
  · linarith [psi_le_self u, log_nonneg hv]
  rw [psi_of_one_le hu]
  exact add_le_add_right (log_le_log (lt_of_lt_of_le zero_lt_one hu) huv) _

private theorem log_slope {u v D : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ D) :
    (v - u) / D ≤ log v - log u := by
  have hv' := hu.trans_le huv
  have hl := log_le_sub_one_of_pos (div_pos hu hv')
  rw [log_div hu.ne' hv'.ne'] at hl
  calc
    _ ≤ (v - u) / v := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hv' hv
    _ = 1 - u / v := by rw [sub_div, div_self hv'.ne']
    _ ≤ _ := by linarith

/-- A uniform lower slope on the spectral interval.  This is the gain in
price from adding the missing row of the block matrix. -/
theorem psi_slope {u v D : ℝ} (hD : 1 ≤ D) (huv : u ≤ v) (hv : v ≤ D) :
    (v - u) / D ≤ psi v - psi u := by
  rcases le_total v 1 with h | h
  · rw [psi_of_le_one h, psi_of_le_one (huv.trans h)]
    exact div_le_self (sub_nonneg.mpr huv) hD
  rw [psi_of_one_le h]
  rcases le_total u 1 with hu | hu
  · rw [psi_of_le_one hu]
    have hl := log_slope zero_lt_one h hv
    rw [log_one, sub_zero] at hl
    have ha := div_le_self (sub_nonneg.mpr hu) hD
    rw [show v - u = (v - 1) + (1 - u) by ring, add_div]
    linarith
  rw [psi_of_one_le hu]
  linarith [log_slope (lt_of_lt_of_le zero_lt_one hu) huv hv]

/-- A product lower bound on any selected singular directions suffices.
In particular, no choice of the order of tied singular values is required. -/
theorem psi_product {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (s : Finset ι) (hp : 0 < ∏ i ∈ s, τ i) :
    (s.card : ℝ) + log (∏ i ∈ s, τ i) ≤ ∑ i, psi (τ i) := by
  have hn := Finset.prod_ne_zero_iff.mp hp.ne'
  rw [Real.log_prod hn]
  calc
    _ = ∑ i ∈ s, (1 + log (τ i)) := by simp [sum_add_distrib]
    _ ≤ ∑ i ∈ s, psi (τ i) :=
      sum_le_sum fun i hi => log_le_psi ((hτ i).lt_of_ne (hn i hi).symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => psi_nonneg (hτ i)

/-- Unit product is the nonsingular case of the cyclic compression. -/
theorem psi_unit_product {h : ℕ} (τ : Fin (h+1) → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (hp : 1 ≤ ∏ i, τ i) :
    (h : ℝ) + 1 ≤ ∑ i, psi (τ i) := by
  have ht := psi_product τ hτ univ (zero_lt_one.trans_le hp)
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at ht
  exact le_trans (le_add_of_nonneg_right (log_nonneg hp)) ht

/-- If a row is added, the total price increases by at least the row energy
divided by the upper bound on the resulting squared singular values. -/
theorem psi_row_gain {ι : Type*} [Fintype ι] (ρ β : ι → ℝ) {D : ℝ}
    (hD : 1 ≤ D) (hle : ∀ i, ρ i ≤ β i) (hb : ∀ i, β i ≤ D) :
    ((∑ i, β i) - ∑ i, ρ i) / D ≤ (∑ i, psi (β i)) - ∑ i, psi (ρ i) := by
  rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  simp only [← div_eq_mul_inv]
  exact sum_le_sum fun i _ => psi_slope hD (hle i) (hb i)

/-- Defect cannot increase under restriction to fewer singular directions. -/
theorem restricted_defect {ι κ : Type*} [Fintype ι] [Fintype κ]
    {β : ι → ℝ} {γ : κ → ℝ} {δ : ℝ}
    (hβ : ∑ i, defect (β i) ≤ δ) (e : κ ↪ ι) (hle : ∀ i, γ i ≤ β (e i)) :
    ∑ i, defect (γ i) ≤ δ := by
  calc
    _ ≤ ∑ i, defect (β (e i)) := sum_le_sum fun i _ => defect_mono (hle i)
    _ = ∑ j ∈ univ.map e, defect (β j) := (sum_map univ e (fun j => defect (β j))).symm
    _ ≤ ∑ j, defect (β j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => defect_nonneg _
    _ ≤ _ := hβ

/-- Dual form of the liminf estimate for cyclic compressions. The squared
product can be attained only in the limit; a strict cut below its supremum
is enough. This formulation avoids compactness or a choice of singular
vectors along the approximating sequence. -/
theorem cyclic_price {h : ℕ} {B a : ℝ} (ha : 0 < a)
    (hcyc : ∀ c : ℝ, 0 < c → c < a⁻¹ →
      ∃ (τ : Fin (h+1) → ℝ) (s : Finset (Fin (h+1))),
        (∀ i, 0 ≤ τ i) ∧ h ≤ s.card ∧ c < ∏ i ∈ s, τ i ∧ (∑ i, psi (τ i)) ≤ B) :
    (h : ℝ) - log a ≤ B := by
  by_contra! hlt
  have hc : exp (B - h) < a⁻¹ := by
    rw [← Real.lt_log_iff_exp_lt (inv_pos.mpr ha), log_inv]
    linarith
  obtain ⟨τ, s, ht, hs, hp, hB⟩ := hcyc _ (exp_pos _) hc
  have hprod := psi_product τ ht s ((exp_pos _).trans hp)
  have hl := Real.log_lt_log (exp_pos _) hp
  rw [log_exp] at hl
  have hs' : (h : ℝ) ≤ s.card := by exact_mod_cast hs
  linarith

/-- The two simultaneous conclusions of the spectral budget lemma. Here
`D` is the exterior eigenvalue energy, `w` the squared row norm, and `L`
the squared grid denominator. The arrays `β, ρ` describe the full operator
and its compression. Each cyclic witness supplies the singular data of a
restriction, the Schur energy bound for the exterior block, and a product
bound on at least `h` singular directions. -/
theorem spectral_defect {ι : Type*} [Fintype ι] {S L w D : ℝ} {h : ℕ}
    (β ρ : ι → ℝ) (hL : 1 ≤ L) (hSL : S ≤ L) (hw : 0 ≤ w)
    (hρ : ∀ i, 0 ≤ ρ i) (hle : ∀ i, ρ i ≤ β i)
    (hβsum : ∑ i, β i = S) (hρsum : ∑ i, ρ i = S - w)
    (hcyc : ∀ c : ℝ, 0 < c → c < (1 + w / L)⁻¹ →
      ∃ (τ : Fin (h+1) → ℝ) (s : Finset (Fin (h+1))) (e : Fin (h+1) ↪ ι),
        (∀ i, 0 ≤ τ i) ∧ h ≤ s.card ∧ c < ∏ i ∈ s, τ i ∧
        (∀ i, τ i ≤ ρ (e i)) ∧ D + (∑ i, τ i) ≤ S - w) :
    (∑ i, defect (β i)) ≤ S - h ∧ D ≤ S - h ∧ 0 ≤ S - h := by
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 < 1 + w/L := by positivity
  have hbudget : (h : ℝ) - log (1 + w/L) ≤ min (∑ i, psi (ρ i)) (S - w - D) := by
    apply cyclic_price ha
    intro c hc hc'
    obtain ⟨τ, s, e, ht, hs, hp, hr, hD⟩ := hcyc c hc hc'
    refine ⟨τ, s, ht, hs, hp, le_min ?_ ?_⟩
    · calc
        _ ≤ ∑ i, psi (ρ (e i)) := sum_le_sum fun i _ => psi_mono (hr i)
        _ = ∑ i ∈ univ.map e, psi (ρ i) := (sum_map univ e (fun i => psi (ρ i))).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => psi_nonneg (hρ i)
    · exact (sum_le_sum (s := univ) (fun i _ => psi_le_self (τ i))).trans (by linarith)
  have hβ (i : ι) : β i ≤ L := by
    have he := single_le_sum (f := β) (fun j _ => (hρ j).trans (hle j)) (mem_univ i)
    exact he.trans (hβsum.le.trans hSL)
  have hg := psi_row_gain ρ β hL hle hβ
  rw [hβsum, hρsum, sub_sub_cancel] at hg
  have hl := log_le_sub_one_of_pos ha
  have hp : (h : ℝ) ≤ ∑ i, psi (β i) := by
    linarith [hbudget.trans (min_le_left _ _)]
  simp only [psi, sum_sub_distrib, hβsum] at hp
  have hdef : (∑ i, defect (β i)) ≤ S - h := by linarith
  refine ⟨hdef, ?_, (sum_nonneg fun i _ => defect_nonneg (β i)).trans hdef⟩
  linarith [hbudget.trans (min_le_right _ _), div_le_self hw hL]

/-- Zero defect forces every squared singular value to be at most one. -/
theorem contraction_of_zero_defect {ι : Type*} [Fintype ι] (β : ι → ℝ)
    (hz : ∑ i, defect (β i) ≤ 0) (i : ι) : β i ≤ 1 := by
  by_contra! hi
  have hu := (single_le_sum (f := fun j => defect (β j))
    (fun j _ => defect_nonneg _) (mem_univ i)).trans hz
  simp only [defect, ite_eq_right (not_le.mpr hi)] at hu
  linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hi) hi.ne']

section Operators

open Module Polynomial

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Squared singular values of a square operator multiply to its squared
determinant, even in dimension zero. -/
theorem singular_product_det {n : ℕ} (T : E →ₗ[ℝ] E) (hn : finrank ℝ E = n) :
    (∏ j : Fin n, (T.singularValues j)^2) = T.det ^ 2 := by
  have h := T.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues hn
  have ha : T.adjoint.det = T.det := by
    let b := stdOrthonormalBasis ℝ E
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial]
  rw [LinearMap.det_comp, ha, ← sq] at h
  simp only [T.sq_singularValues_fin hn]
  exact h.symm

/-- The spectral budget for actual linear maps. `R` is the lower block
and `Y` restores the missing row. A cyclic space can depend on the chosen
strict cut `c`. For the nonsingular branch its determinant suffices;
otherwise the only needed test is the characteristic quotient applied
to the chosen unit vector. -/
theorem spectral_defect_of_maps {h : ℕ} {S L w D : ℝ}
    (Y : E →ₗ[ℝ] F) (R : E →ₗ[ℝ] E)
    (hL : 1 ≤ L) (hSL : S ≤ L) (hw : 0 ≤ w)
    (hRY : ∀ x, ‖R x‖ ≤ ‖Y x‖)
    (hY : (∑ i : Fin (finrank ℝ E), (Y.singularValues i)^2) = S)
    (hR : (∑ i : Fin (finrank ℝ E), (R.singularValues i)^2) = S - w)
    (hcyc : ∀ c : ℝ, 0 < c → c < (1 + w / L)⁻¹ →
      ∃ (P : Submodule ℝ E) (T : P →ₗ[ℝ] P),
        finrank ℝ P = h + 1 ∧ (∀ x : P, (T x : E) = R x) ∧
        D + (∑ i : Fin (h+1), (T.singularValues i)^2) ≤ S - w ∧
        (1 ≤ T.det ^ 2 ∨ ∃ (p : ℝ[X]) (x : P), T.charpoly = X * p ∧
          ‖x‖ = 1 ∧ c < ‖aeval T p x‖^2)) :
    (∑ i : Fin (finrank ℝ E), defect ((Y.singularValues i)^2)) ≤ S - h ∧
      D ≤ S - h ∧ 0 ≤ S - h := by
  refine spectral_defect (fun i : Fin (finrank ℝ E) => (Y.singularValues i)^2)
    (fun i => (R.singularValues i)^2) hL hSL hw (fun _ => sq_nonneg _) ?_ hY hR ?_
  · intro i
    exact pow_le_pow_left₀ (R.singularValues_nonneg _)
      (singularValues_compression R Y LinearMap.id (fun _ => le_rfl) hRY i) _
  intro c hc hc'
  obtain ⟨P, T, hn, hT, hD, hchoice⟩ := hcyc c hc hc'
  have hprod : ∃ s : Finset (Fin (h+1)), h ≤ s.card ∧ c < ∏ j ∈ s, (T.singularValues j)^2 := by
    rcases hchoice with hdet | ⟨p, x, hp, hx, hpx⟩
    · refine ⟨univ, by simp, ?_⟩
      rw [singular_product_det T hn]
      have hden : 1 ≤ 1 + w / L := le_add_of_nonneg_right
        (div_nonneg hw (zero_le_one.trans hL))
      exact hc'.trans_le ((inv_le_one_of_one_le₀ hden).trans hdet)
    obtain ⟨s, hs, hp'⟩ := cyclic_adjugate_product T hn p hp x hx hpx
    exact ⟨s, hs.ge, hp'⟩
  obtain ⟨s, hs, hp⟩ := hprod
  have hdim : h+1 ≤ finrank ℝ E := hn.symm.le.trans P.finrank_le
  refine ⟨fun i => (T.singularValues i)^2, s, Fin.castLEEmb hdim,
    (fun _ => sq_nonneg _), hs, hp, ?_, hD⟩
  intro i
  have hTR (x : P) : ‖T x‖ ≤ ‖R (P.subtype x)‖ := by
    change ‖(T x : E)‖ ≤ ‖R x‖
    rw [hT]
  exact pow_le_pow_left₀ (T.singularValues_nonneg _)
    (singularValues_compression T R P.subtype (fun _ => le_rfl) hTR i) _

end Operators

end ATG.Second
