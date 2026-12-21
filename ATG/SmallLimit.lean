module

public import ATG.SmallLimit.Density
public import ATG.SmallLimit.Perturb
public import ATG.SmallBound
public import ATG.OddLift

@[expose] public section

/-!
# The limiting boundary in the small dimensions

The proof uses density with a fixed determinant followed by a fixed
integral perturbation. It proves convergence without a quantitative rate.
-/

namespace ATG
open Filter Topology Matrix

namespace SmallLimit

variable {n : ℕ}

noncomputable def gap (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2)

theorem gap_continuous : Continuous (gap (n := n)) := by
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_id.matrix_elem i j).sub continuous_const).pow 2

theorem gap_scalar (α : ℝ) (ha : 1 ≤ α) :
    gap (α • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.sqrt n * (α-1) := by
  have row (i j : Fin n) :
      ((α • (1 : Matrix (Fin n) (Fin n) ℝ)) i j -
        (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2 =
      if i = j then (α-1)^2 else 0 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  unfold gap
  simp only [row, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr ha)]

theorem fixed_approx (hn : 0 < n) (r : ℕ) (α : ℝ) (ha : 1 ≤ α)
    (hpow : α^n = 2^r) (z : ℝ) (hz : Real.sqrt n * (α-1) < z) :
    ∀ᶠ b : ℕ in atTop, ∃ C : Matrix (Fin n) (Fin n) ℤ,
      C.det = (2:ℤ)^(b*n+r) ∧ (∃ i j, Odd (C.adjugate i j)) ∧
      gap (((2:ℝ)^b)⁻¹ • (Int.castRingHom ℝ).mapMatrix C) < z := by
  have hcl := scalar_closure hn r α (by linarith) hpow
  have hopen : {A : Matrix (Fin n) (Fin n) ℝ | gap A < z} ∈
      𝓝 (α • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (gap_continuous.tendsto _).eventually (gt_mem_nhds ((gap_scalar α ha).trans_lt hz))
  obtain ⟨D, hd, hdet, m, H, hh⟩ := mem_closure_iff_nhds.mp hcl _ hopen
  change gap D < z at hd
  have hH : H.det = (2:ℤ)^(m*n+r) := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_det]
    change ((Int.castRingHom ℝ).mapMatrix H).det = _
    rw [← hh, det_smul, Fintype.card_fin, hdet, Int.cast_pow, Int.cast_ofNat,
      pow_add, pow_mul]
  obtain ⟨J,hJ⟩ := perturbation hn H (by rw [hH]; positivity)
  have hf : Tendsto (fun b : ℕ => D + ((2:ℝ)^b)⁻¹ • (Int.castRingHom ℝ).mapMatrix J)
      atTop (𝓝 D) := by
    have hp := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    simpa using (tendsto_const_nhds (x := D)).add
      (hp.smul (tendsto_const_nhds (x := (Int.castRingHom ℝ).mapMatrix J)))
  filter_upwards [eventually_gt_atTop m,
    ((gap_continuous.tendsto D).comp hf).eventually (gt_mem_nhds hd)] with b hb hgap
  have he : Even ((2:ℤ)^(b-m)) := by
    apply even_iff_two_dvd.mpr
    exact dvd_pow_self _ (by omega)
  obtain ⟨hdet',hodd⟩ := hJ _ he
  refine ⟨(2:ℤ)^(b-m) • H + J, ?_, hodd, ?_⟩
  · rw [hdet', det_smul, Fintype.card_fin, hH, ← pow_mul, ← pow_add]
    congr 1
    rw [← add_assoc, ← add_mul, Nat.sub_add_cancel hb.le]
  · have heq : (Int.castRingHom ℝ).mapMatrix ((2:ℤ)^(b-m) • H) = (2:ℝ)^b • D := by
      calc
        _ = (2:ℝ)^(b-m) • (Int.castRingHom ℝ).mapMatrix H := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            smul_eq_mul, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        _ = _ := by rw [← hh, smul_smul, ← pow_add, Nat.sub_add_cancel hb.le]
    rw [map_add, heq, smul_add, inv_smul_smul₀ (by positivity : (2:ℝ)^b ≠ 0)]
    exact hgap

end SmallLimit

/-- The infimum of the admissible absolute errors for one lost rank. -/
noncomputable def first_error (n b q : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
    Grid ((2:ℤ)^b) Z ∧ Z.rank < n ∧ error ((2:ℤ)^q) Z K = e}

/-- The infimum is attained: after clearing denominators, the cost is a
nonnegative integer and the set of feasible costs contains a deletion. -/
theorem first_error_isLeast {n : ℕ} (b q : ℕ) (hn : 0 < n) :
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank < n ∧ error ((2:ℤ)^q) Z K = e} (first_error n b q) := by
  let d := (2:ℤ)^b
  let M := (2:ℤ)^q
  have hd : 0 < d := by unfold d; positivity
  let P : ℤ → Prop := fun a => ∃ A K : Matrix (Fin n) (Fin n) ℤ,
    (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).det = 0 ∧
    (∑ i, ∑ j, (A i j)^2) = a
  have hbound : ∃ z, ∀ a, P a → z ≤ a := by
    refine ⟨0, ?_⟩
    rintro a ⟨A,K,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hinh : ∃ a, P a := by
    obtain ⟨A,K,hdet,_⟩ := (model_iff (n:=n) d M hd 1).mp (small_delete b q hn)
    exact ⟨_,A,K,hdet,rfl⟩
  obtain ⟨a,⟨A,K,hdet,hA⟩,hmin⟩ := Int.exists_least_of_bdd hbound hinh
  have he : IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid d Z ∧ Z.rank < n ∧ error M Z K = e} (Real.sqrt a / d) := by
    constructor
    · exact (model_iff d M hd _).mpr ⟨A,K,hdet,by rw [hA]⟩
    · intro e he
      obtain ⟨A',K',hdet',herr⟩ := (model_iff (n:=n) d M hd e).mp he
      rw [← herr]
      apply div_le_div_of_nonneg_right _ (Int.cast_pos.mpr hd).le
      exact Real.sqrt_le_sqrt (Int.cast_le.mpr (hmin _ ⟨A',K',hdet',rfl⟩))
  unfold first_error
  exact he.csInf_eq.symm ▸ he

/-- A matrix at the determinant boundary with an odd cofactor gives an
actual singular lift whose decoded error is the distance of C/d to I. -/
theorem first_error_le_gap {n : ℕ} (b r : ℕ) (hn : 0 < n)
    (C : Matrix (Fin n) (Fin n) ℤ) (hdet : C.det = (2:ℤ)^(b*n+r))
    (hodd : ∃ i j, Odd (C.adjugate i j)) :
    first_error n b (b*(n-1)+r) ≤
      SmallLimit.gap (((2:ℝ)^b)⁻¹ • (Int.castRingHom ℝ).mapMatrix C) := by
  obtain ⟨K,hK⟩ := odd_lift (b*n+r) C (dvd_of_eq hdet.symm) hodd
  let A := C - (2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ)
  apply (first_error_isLeast b _ hn).2
  apply (model_iff _ _ (by positivity) _).mpr
  refine ⟨A,K,?_,?_⟩
  · have he : b + (b*(n-1)+r) = b*n+r := by
      rw [← add_assoc, add_comm b, ← Nat.mul_succ,
        show (n-1).succ = n by omega]
    simp only [A, add_sub_cancel, ← pow_add, he]
    exact hK
  · have hh (i j : Fin n) :
        (((2:ℝ)^b)⁻¹ • (Int.castRingHom ℝ).mapMatrix C) i j -
        (1 : Matrix (Fin n) (Fin n) ℝ) i j = (A i j : ℝ) / (2:ℝ)^b := by
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
      field_simp
    unfold SmallLimit.gap
    simp only [hh, div_pow, ← Finset.sum_div, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Exact small-dimension limit, with the positive root α specified algebraically. -/
theorem small_limit_of_pow {n : ℕ} (r : ℕ) (hn : 0 < n) (α : ℝ)
    (ha : 1 ≤ α) (hpow : α^n = (2:ℝ)^r) :
    Tendsto (fun b : ℕ => first_error n b (b*(n-1)+r)) atTop
      (𝓝 (min 1 (Real.sqrt n * (α-1)))) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    apply Eventually.of_forall
    intro b
    obtain ⟨Z,K,hg,hr,he⟩ := (first_error_isLeast b (b*(n-1)+r) hn).1
    exact hz.trans_le ((small_error_lower b r hn α ha hpow Z K hg hr).trans_eq he)
  · intro z hz
    rcases min_lt_iff.mp hz with h | h
    · exact Eventually.of_forall fun b =>
        ((first_error_isLeast b (b*(n-1)+r) hn).2 (small_delete b _ hn)).trans_lt h
    · filter_upwards [SmallLimit.fixed_approx hn r α ha hpow z h] with b hb
      obtain ⟨C,hdet,hodd,hgap⟩ := hb
      exact (first_error_le_gap b r hn C hdet hodd).trans_lt hgap

/-- Limit of the least actual errors, with q = b(n−1)+r. -/
theorem small_limit {n : ℕ} (r : ℕ) (hn : 0 < n) :
    Tendsto (fun b : ℕ => first_error n b (b*(n-1)+r)) atTop
      (𝓝 (min 1 (Real.sqrt n * (((2:ℝ)^r)^((n:ℝ)⁻¹) - 1)))) := by
  exact small_limit_of_pow r hn _
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity))
    (Real.rpow_inv_natCast_pow (by positivity) hn.ne')

end ATG

