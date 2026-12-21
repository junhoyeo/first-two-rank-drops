module

public import ATG.Smith.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
Lift a binary frame to an integral matrix with an odd scalar left inverse.
No choice of Smith normal form is needed.
-/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Choose a binary left inverse and take its integral representatives. -/
theorem smith_binary_left_inverse (X : Matrix ι (Fin k) ℤ)
    (h : LinearIndependent (ZMod 2) (X.map (Int.castRingHom (ZMod 2))).col) :
    ∃ Y : Matrix (Fin k) ι ℤ,
      (Y * X).map (Int.castRingHom (ZMod 2)) = 1 := by
  classical
  let X' := X.map (Int.castRingHom (ZMod 2))
  have hinj : Function.Injective X'.mulVecLin := Matrix.mulVec_injective_iff.mpr h
  obtain ⟨f,hf⟩ := X'.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let Y' := LinearMap.toMatrix' f
  let Y := Y'.map (fun z => (z.val : ℤ))
  have hY : Y.map (Int.castRingHom (ZMod 2)) = Y' := by
    ext i j
    simp [Y]
  refine ⟨Y, ?_⟩
  rw [Matrix.map_mul, hY]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one]
  exact (congrArg (fun g => g.comp X'.mulVecLin) (Matrix.toLin'_toMatrix' f)).trans hf

/-- The adjugate of the lifted product clears all odd denominators at once. -/
theorem smith_odd_left_inverse (X : Matrix ι (Fin k) ℤ)
    (h : LinearIndependent (ZMod 2) (X.map (Int.castRingHom (ZMod 2))).col) :
    ∃ a : ℤ, Odd a ∧ ∃ J : Matrix (Fin k) ι ℤ,
      J * X = a • (1 : Matrix (Fin k) (Fin k) ℤ) := by
  obtain ⟨Y,hY⟩ := smith_binary_left_inverse X h
  refine ⟨(Y * X).det, ?_, (Y * X).adjugate * Y, ?_⟩
  · apply ZMod.intCast_eq_one_iff_odd.mp
    rw [Int.cast_det]
    change ((Y * X).map (Int.castRingHom (ZMod 2))).det = 1
    rw [hY, det_one]
  · rw [Matrix.mul_assoc, Matrix.adjugate_mul]

/-- Full column rank of a frame with an odd scalar left inverse. -/
private theorem frame_rank (X : Matrix ι (Fin k) ℤ) (J : Matrix (Fin k) ι ℤ)
    (a : ℤ) (ha : Odd a) (h : J * X = a • (1 : Matrix (Fin k) (Fin k) ℤ)) :
    k ≤ (X.map (Int.castRingHom ℝ)).rank := by
  have ha' : a ≠ 0 := by
    intro he
    simp [he] at ha
  have hn : (J * X).det ≠ 0 := by
    rw [h, Matrix.det_smul, det_one, mul_one]
    exact pow_ne_zero _ ha'
  have hr : ((J * X).map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((J * X).map (fun z => (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hn
  have hf := Matrix.rank_of_det_ne_zero hr
  rw [Fintype.card_fin, Matrix.map_mul] at hf
  exact hf.symm.le.trans (Matrix.rank_mul_le_right _ _)

/-- Every independent modular frame can be killed by a single integral lift. -/
theorem smith_exists_lift (p : ℕ) (C : Matrix ι ι ℤ) (k : ℕ)
    (hr : k ≤ smithCount p C) :
    ∃ K : Matrix ι ι ℤ,
      ((C + ((2 : ℤ)^p) • K).map (fun z => (z : ℝ))).rank + k ≤ Fintype.card ι := by
  classical
  obtain ⟨x,hx,hi⟩ := (smithCount_iff_frame p C k).mp hr
  let X : Matrix ι (Fin k) ℤ := Matrix.of fun i j => x j i
  have hdiv : ∀ i j, (2 : ℤ)^p ∣ (C * X) i j := fun i j => hx j i
  choose f hf using hdiv
  let W : Matrix ι (Fin k) ℤ := Matrix.of f
  have hW : C * X = (2 : ℤ)^p • W := Matrix.ext hf
  obtain ⟨a,ha,J,hJ⟩ := smith_odd_left_inverse X hi
  have hcop : IsCoprime a ((2 : ℤ)^p) := ha.isCoprime_two.pow_right
  obtain ⟨u,v,huv⟩ := hcop
  let K := -(v • C + u • (W * J))
  have hprod : (C + ((2 : ℤ)^p) • K) * X = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul]
    have heq : K * X = -(v • (C * X) + u • (a • W)) := by
      dsimp only [K]
      rw [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, hJ, Matrix.mul_smul, Matrix.mul_one]
    rw [heq, hW, smul_neg, ← sub_eq_add_neg, sub_eq_zero, smul_smul, smul_smul,
      ← add_smul, add_comm, huv, one_smul]
  have hm : (C + ((2 : ℤ)^p) • K).map (Int.castRingHom ℝ) *
      X.map (Int.castRingHom ℝ) = 0 := by
    rw [← Matrix.map_mul, hprod]
    ext i j
    simp
  exact ⟨K, le_trans (Nat.add_le_add_left (frame_rank X J a ha hJ) _)
    (Matrix.rank_add_rank_le_card_of_mul_eq_zero hm)⟩

end ATG
