module

public import ATG.Smith.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Bound the real nullity of any lift using an integral system of tests for
the binary kernel. The Gram matrix of the lift and the tests is nonsingular:
any integral kernel vector would be even, contradicting infinite descent.
-/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι]

private theorem even_kernel_det_ne [DecidableEq ι] (G : Matrix ι ι ℤ)
    (h : ∀ v, G *ᵥ v = 0 → ∀ i, (2 : ℤ) ∣ v i) : G.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  suffices ∀ t : ℕ, ∀ u : ι → ℤ, (u i).natAbs = t → G *ᵥ u = 0 → u i = 0 from
    hi (this _ v rfl hk)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u hu hker
    by_contra hn
    choose w hw using h u hker
    have heq : u = (2 : ℤ) • w := funext hw
    rw [heq, Matrix.mulVec_smul, smul_eq_zero] at hker
    rw [hw i, Int.natAbs_mul] at hu
    have hlt : (w i).natAbs < t := by
      have : (u i).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp hn
      rw [hw i, Int.natAbs_mul] at this
      norm_num at this hu
      omega
    exact hn (by rw [hw i, ih _ hlt w rfl (hker.resolve_left (by decide)), mul_zero])

/-- The number of integral tests jointly detecting every primitive kernel
vector bounds the real nullity. -/
theorem corank_le_of_even_joint_kernel {r : ℕ} (B : Matrix ι ι ℤ)
    (D : Matrix (Fin r) ι ℤ)
    (h : ∀ v, B *ᵥ v = 0 → D *ᵥ v = 0 → ∀ i, (2 : ℤ) ∣ v i) :
    Fintype.card ι ≤ (B.map (fun z => (z : ℝ))).rank + r := by
  classical
  let G := Bᵀ * B + Dᵀ * D
  have hn : G.det ≠ 0 := by
    apply even_kernel_det_ne
    intro v hv
    have hz := congrArg (fun w => v ⬝ᵥ w) hv
    change v ⬝ᵥ (Bᵀ * B + Dᵀ * D) *ᵥ v = v ⬝ᵥ 0 at hz
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose,
      dotProduct_zero] at hz
    have hnn (x : ι → ℤ) : 0 ≤ x ⬝ᵥ x :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hnn' (x : Fin r → ℤ) : 0 ≤ x ⬝ᵥ x :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [add_eq_zero_iff_of_nonneg (hnn _) (hnn' _), dotProduct_self_eq_zero,
      dotProduct_self_eq_zero] at hz
    exact h v hz.1 hz.2
  let X := B.map (Int.castRingHom ℝ)
  let Y := D.map (Int.castRingHom ℝ)
  have hdet : (G.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change (G.map (fun z => (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hn
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [show G = Bᵀ * B + Dᵀ * D from rfl, Matrix.map_add _ (map_add _),
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_map] at hfull
  have hadd (U V : Matrix ι ι ℝ) : (U + V).rank ≤ U.rank + V.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hy : Y.rank ≤ r := by simpa using Y.rank_le_card_height
  exact hfull.symm.le.trans <| (hadd (Xᵀ * X) (Yᵀ * Y)).trans <|
    Nat.add_le_add (Matrix.rank_mul_le_right _ _) ((Matrix.rank_mul_le_right _ _).trans hy)

/-- Lift coordinates on the binary solution space to integral tests. -/
private theorem smith_tests (p : ℕ) (C : Matrix ι ι ℤ) :
    ∃ D : Matrix (Fin (smithCount p C)) ι ℤ, ∀ x : ι → ℤ,
      (∀ i, (2 : ℤ)^p ∣ (C *ᵥ x) i) → D *ᵥ x = 0 → ∀ i, (2 : ℤ) ∣ x i := by
  classical
  let S := smithSpace p C
  let e : S ≃ₗ[ZMod 2] (Fin (smithCount p C) → ZMod 2) :=
    (Module.finBasis (ZMod 2) S).equivFun
  obtain ⟨f,hf⟩ := e.toLinearMap.exists_extend
  let D := (LinearMap.toMatrix' f).map (fun z => (z.val : ℤ))
  have hD : D.map (Int.castRingHom (ZMod 2)) = LinearMap.toMatrix' f := by
    ext i j
    simp [D]
  refine ⟨D, ?_⟩
  intro x hx hdx i
  let u : S := ⟨fun j => (x j : ZMod 2), x, hx, rfl⟩
  have hfu : f u.val = 0 := by
    rw [← LinearMap.toMatrix'_mulVec f, ← hD]
    funext a
    change (D.map (Int.castRingHom (ZMod 2)) *ᵥ ((Int.castRingHom (ZMod 2)) ∘ x)) a = 0
    rw [← RingHom.map_mulVec, hdx]
    simp
  have he : e u = 0 := by
    change e.toLinearMap u = 0
    rw [← hf]
    exact hfu
  have hu := e.injective (he.trans (map_zero e).symm)
  have hxi : (x i : ZMod 2) = 0 := congrArg (fun y : S => y.val i) hu
  exact even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp hxi)

theorem smithCount_bound (p : ℕ) (C K : Matrix ι ι ℤ) :
    Fintype.card ι ≤ ((C + (2 : ℤ)^p • K).map (fun z => (z : ℝ))).rank + smithCount p C := by
  obtain ⟨D,hD⟩ := smith_tests p C
  refine corank_le_of_even_joint_kernel _ D fun x hx => hD x ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec] at hx
  intro i
  refine ⟨-((K *ᵥ x) i), ?_⟩
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left (congrFun hx i)

end ATG
