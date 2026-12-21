module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix Filter Topology

/-!
Density at a scalar target with determinant a power of two. Elementary
shears admit dyadic approximations without changing their determinant;
a finite product implements each two-coordinate diagonal rescaling.
-/

namespace ATG.SmallLimit

variable {n : ℕ}

/-- Dyadic matrices with a prescribed real determinant. -/
def fixedDet (n : ℕ) (D : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.det = D ∧ ∃ m : ℕ, ∃ H : Matrix (Fin n) (Fin n) ℤ,
    (2 : ℝ)^m • A = (Int.castRingHom ℝ).mapMatrix H}

private theorem multiply {D : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (ha : A ∈ closure (fixedDet n 1)) (hb : B ∈ closure (fixedDet n D)) :
    A * B ∈ closure (fixedDet n D) := by
  refine map_mem_closure₂ (f := (· * ·)) continuous_mul ha hb ?_
  rintro P ⟨hp,m,H,hh⟩ Q ⟨hq,k,K,hk⟩
  refine ⟨by rw [det_mul, hp, hq, one_mul], m+k, H*K, ?_⟩
  rw [map_mul, ← hh, ← hk, pow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem dyadic_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => (⌊x * 2^m⌋ : ℝ) / 2^m) atTop (𝓝 x) := by
  have h : Tendsto (fun m : ℕ => x - 1 / (2 : ℝ)^m) atTop (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro m
    dsimp
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one (x * 2^m)]
  · intro m
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

private theorem shear {i j : Fin n} (hij : i ≠ j) (x : ℝ) :
    transvection i j x ∈ closure (fixedDet n 1) := by
  have hc : Continuous (transvection i j : ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    apply continuous_matrix
    intro a b
    by_cases h : i = a ∧ j = b
    · simp only [transvection, Matrix.add_apply, single_apply, ite_eq_left h]
      exact continuous_const.add continuous_id
    · simp only [transvection, Matrix.add_apply, single_apply, ite_eq_right h]
      exact continuous_const
  refine mem_closure_of_tendsto ((hc.tendsto x).comp (dyadic_tendsto x))
    (Eventually.of_forall fun m => ?_)
  let a := ⌊x * 2^m⌋
  refine ⟨det_transvection_of_ne i j hij _, m, (2:ℤ)^m • 1 + single i j a, ?_⟩
  change (2 : ℝ)^m • (1 + single i j ((a : ℝ) / 2^m)) = _
  rw [smul_add, smul_single, smul_eq_mul, mul_div_cancel₀ _ (by positivity), map_add]
  congr 1
  · ext b c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Matrix.one_apply,
      apply_ite Int.cast, Int.cast_zero, Int.cast_one]
  · rw [RingHom.mapMatrix_apply, map_single]
    rfl

private theorem rescale {i j : Fin n} (hij : i ≠ j) {x : ℝ} (hx : x ≠ 0) :
    diagonal (fun a => if a = i then x else if a = j then x⁻¹ else 1) ∈
      closure (fixedDet n 1) := by
  have he :
      diagonal (fun a => if a = i then x else if a = j then x⁻¹ else 1) =
      transvection i j (x-1) * (transvection j i 1 *
        (transvection i j (x⁻¹-1) * transvection j i (-x))) := by
    ext a b
    by_cases hi : a = i
    · subst a
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij,
        transvection_mul_apply_of_ne _ _ _ _ hij.symm, diagonal_apply, ↓reduceIte]
      simp only [transvection, Matrix.add_apply, single_apply, Matrix.one_apply]
      split_ifs <;> first | (exfalso; tauto) | (field_simp; ring)
    · by_cases hj : a = j
      · subst a
        simp only [transvection_mul_apply_same,
          transvection_mul_apply_of_ne _ _ _ _ hij.symm, diagonal_apply, ite_eq_right hi, ↓reduceIte]
        simp only [transvection, Matrix.add_apply, single_apply, Matrix.one_apply]
        split_ifs <;> first | (exfalso; tauto) | (field_simp; ring)
      · simp only [transvection_mul_apply_of_ne _ _ _ _ hi,
          transvection_mul_apply_of_ne _ _ _ _ hj, diagonal_apply, ite_eq_right hi, ite_eq_right hj]
        simp [transvection, Matrix.one_apply, Ne.symm hj]
  rw [he]
  exact multiply (shear hij _) (multiply (shear hij.symm _)
    (multiply (shear hij _) (shear hij.symm _)))

private theorem populate (i : Fin n) (r : ℕ) (x : ℝ) (hx : x ≠ 0)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    diagonal (fun a => if a = i then 2^r * (x⁻¹)^s.card else
      if a ∈ s then x else 1) ∈ closure (fixedDet n (2^r)) := by
  induction s using Finset.induction with
  | empty =>
    apply subset_closure
    refine ⟨?_, 0, diagonal (fun a => if a = i then (2:ℤ)^r else 1), ?_⟩
    · simp [det_diagonal]
    · ext a b
      simp [diagonal_apply, RingHom.mapMatrix_apply]
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, not_or] at hi
    have hp := multiply (rescale (Ne.symm hi.1) hx) (ih hi.2)
    rw [diagonal_mul_diagonal] at hp
    convert hp using 2
    funext b
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    by_cases hb : b = i
    · subst b
      simp [hi.1, mul_comm]
      ring
    by_cases hc : b = a
    · subst b
      simp [hb,ha]
    simp [hb,hc]

/-- The scalar target is in the closure of dyadic matrices with the exact determinant. -/
theorem scalar_closure (hn : 0 < n) (r : ℕ) (x : ℝ) (hx : x ≠ 0)
    (hxpow : x^n = 2^r) :
    x • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ closure (fixedDet n (2^r)) := by
  let i : Fin n := ⟨0,hn⟩
  have h := populate i r x hx (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have he : 2^r * (x⁻¹)^(Finset.univ.erase i).card = x := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      ← hxpow, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx), ← pow_succ']
    rw [Nat.sub_add_cancel hn]
  rw [he] at h
  convert h using 1
  ext a b
  by_cases ha : a = i <;> simp [Matrix.smul_apply, Matrix.one_apply, diagonal_apply, ha]

end ATG.SmallLimit

