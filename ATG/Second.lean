module

public import ATG.Second.SpectralBridge
public import ATG.SecondSpectral.Budget
public import ATG.SecondCompat
public import ATG.SecondMinpoly
public import ATG.SecondDenom
public import ATG.SecondCyclic
public import ATG.SecondKernel

@[expose] public section

/-!
# A singular decoded matrix below the two-deletion threshold

If the decoded matrix has two available rank losses modulo 2^(b+q),
then below cost 2d² a singular decoded matrix costs strictly more than
the two disjoint paths. No dimension bound is used.
-/

namespace ATG.Second
open Polynomial Matrix Module Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_ne_of_cost {g : ℤ[X]} (hg : g.Monic) (d : ℤ)
    (hc : rootCost g < (d : ℝ)^2) : g.eval (-d) ≠ 0 := by
  intro hz
  have hdiv := dvd_iff_isRoot.mpr (show g.IsRoot (-d) from hz)
  have h := cost_dvd (monic_X_sub_C _) hg hdiv
  rw [cost_linear,Int.cast_neg,neg_sq] at h
  exact hc.not_ge h

private theorem integer_energy (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u : ι → ℤ) (hu : u ≠ 0)
    (hk : (d • (1 : Matrix ι ι ℤ) + A) *ᵥ u = 0) :
    ∃ S : ℕ, (∑ i, ∑ j, (A i j)^2) = (S : ℤ) + d^2 ∧ (S : ℤ) < d^2 := by
  obtain ⟨_,_,_,_,_,hY,_,_⟩ := Block.matrix_data d A u hu hk hm
  have hnn := (sum_nonneg (s := univ) (fun _ _ => sq_nonneg _)).trans_eq hY
  have hc : d^2 ≤ (∑ i, ∑ j, (A i j)^2) := by exact_mod_cast sub_nonneg.mp hnn
  exact ⟨((∑ i, ∑ j, (A i j)^2) - d^2).toNat, by omega, by omega⟩

/-- Strictness of the two-path lower bound when the decoded integer
matrix is singular and the energy is below the cost of two deletions. -/
theorem singular_strict (b q : ℕ) (hb : 0 < b) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*((2:ℤ)^b)^2)
    (hs : ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A).det = 0)
    (hc : 2 ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix ι ι ℤ) + A)) :
    (↑(2 * min ((q+b-1)/b) ((2^b)^2) : ℕ) : ℤ) < ∑ i, ∑ j, (A i j)^2 := by
  obtain ⟨u,v,hu,hv,hpair,hl,hr⟩ := kernel_pair _ A hm hs
  have hu' := primitive_ne hu
  obtain ⟨S,hS,hsmall⟩ := integer_energy _ A hm u hu' hr
  have hsmall' : S < (2^b)^2 := by exact_mod_cast hsmall
  have hS' : (∑ i, ∑ j, (A i j : ℝ)^2) = (S : ℝ) + ((2 : ℝ)^b)^2 := by
    exact_mod_cast hS
  let hP := Compat.invariant ((2:ℤ)^b) A v hl
  obtain ⟨g,h,D,_,data⟩ := exists_cyclicData_restrict A (Compat.W v) hP
  have md := Compat.matrixData b A u v hpair hl hP data
  have hgcost := md.cost hS'
  have hcost : rootCost g < (((2:ℤ)^b : ℤ) : ℝ)^2 :=
    hgcost.trans_lt (by exact_mod_cast hsmall)
  have hgn := eval_ne_of_cost md.mg _ hcost
  have hhn := eval_ne_of_cost md.mh _ ((cost_dvd md.mh md.mg md.dvd).trans_lt hcost)
  obtain ⟨h₁,h₂⟩ := denominators _ A _ u v hu hv hpair hl hr hc g h D data
  rw [pow_add] at h₁ h₂
  rw [hS,add_comm (S : ℤ)]
  suffices 2 * min ((q+b-1)/b) ((2^b)^2) < (2^b)^2 + S by exact_mod_cast this
  apply second_of_spectral_data hb hsmall' g h (v ⬝ᵥ u) md.mg md.mh hgn hhn h₁ h₂
  · intro hmain
    have hmin := (minpoly_compression _ A u v hpair hr (hP := hP) g data.g_minpoly).symm
    have cert := CyclicData.certificate (A := A) (v := v) data
    obtain ⟨hdef,hres,_⟩ := Block.integral_spectral_budget A hu hv hpair hr hm
      g md.mg hgn hmin cert.kill hmain
    have hreal : (↑(∑ i, ∑ j, (A i j)^2) : ℝ) - ((2 : ℝ)^b)^2 = S := by
      rw [hS]
      push_cast
      ring
    rw [hreal] at hdef hres
    rw [md.char_restrict u hu' hr,schur_map,schur_map,cost_mul _ _ md.mg md.md,
      add_sub_cancel_left] at hres
    apply md.main_of_spectrum hS' u hu' hr hres hdef
    intro hzero
    have hz : (S : ℝ) + 1 - g.natDegree = 0 := by
      rw [← hzero]; push_cast; ring
    rw [hz] at hdef
    exact md.contraction u hu' hr hdef
  · intro _ _
    exact md.exceptional hb (Block.unit u).ofLp (unit_coordinates u hu')
      (coordinates_eigen A u hr) hS'

end ATG.Second
