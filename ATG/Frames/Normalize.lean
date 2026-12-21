module

public import ATG.Smith
public import ATG.Paths.Frame
public import ATG.Support.Basic
public import ATG.FrameOrder
public import Mathlib.Data.Sym.Card

@[expose] public section

/-!
# Normalizing the kernel frame

The parity witnesses already identify an odd minor. Right multiplication
by the inverse of that minor normalizes the chosen rows modulo 2^p.
Simultaneous permutation then enumerates the normalized frames by multisets.
-/

namespace ATG.Frames
open Matrix Finset

abbrev Vec (p k : ℕ) := Fin k → ZMod (2^p)

variable {n k : ℕ}

/-- Rowwise congruences, with all residue arithmetic performed in ZMod. -/
def fits (d : ℕ) {p : ℕ} (X : Fin n → Vec p k) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i, (∑ j, A i j • X j) = (-(d:ℤ)) • X i

theorem fits_iff {p : ℕ} (d : ℕ) (X : Matrix (Fin n) (Fin k) (ZMod (2^p)))
    (A : Matrix (Fin n) (Fin n) ℤ) :
    fits d X A ↔ ((d:ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + A).map
      (Int.castRingHom (ZMod (2^p))) * X = 0 := by
  let φ := Int.castRingHom (ZMod (2^p))
  have he : ((d:ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + A).map φ =
      (d : ZMod (2^p)) • 1 + A.map φ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, φ, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ite, Int.cast_zero, Int.cast_one]
  rw [he, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  constructor
  · intro hf
    ext i l
    have hx := congrFun (hf i) l
    simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_neg,
      Int.cast_natCast, neg_mul] at hx
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, φ, Int.coe_castRingHom, Matrix.zero_apply]
    exact add_eq_zero_iff_eq_neg.mpr (by simpa using congrArg Neg.neg hx.symm)
  · intro heq i
    funext l
    have hx := congrArg (fun B => B i l) heq
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, φ, Int.coe_castRingHom, Matrix.zero_apply] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_neg,
      Int.cast_natCast, neg_mul]
    exact eq_neg_of_add_eq_zero_right hx

/-- Any feasible residual admits a modular solution frame with an identity
minor. The chosen minor need not yet occur in the first rows. -/
theorem normalize (b q : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : k ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A)) :
    ∃ f : Fin k ↪ Fin n, ∃ X : Fin n → Vec (b+q) k,
      (∀ i, X (f i) = (1 : Matrix (Fin k) (Fin k) (ZMod (2^(b+q)))) i) ∧ fits (2^b) X A := by
  obtain ⟨f,v,hv,hpar⟩ := Paths.frame b q k A h
  let p := b+q
  let U := Matrix.of fun i j => v j i
  let D := U.submatrix f id
  have hparity : D.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i j
    change (v j (f i) : ZMod 2) = _
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ZMod.intCast_eq_one_iff_odd, ← Int.not_even_iff_odd, even_iff_two_dvd]
      exact fun hh => ((hpar i i).mp hh) rfl
    · rw [ite_eq_right hij, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (hpar j i).mpr (Ne.symm hij)
  have hodd : Odd D.det := by
    rw [← ZMod.intCast_eq_one_iff_odd, Int.cast_det]
    change (D.map (Int.castRingHom (ZMod 2))).det = _
    rw [hparity, det_one]
  let φ := Int.castRingHom (ZMod (2^p))
  have hu : IsUnit (D.map φ).det := by
    obtain ⟨a,c,hac⟩ := hodd.isCoprime_two.pow_right (n:=p)
    have hy := congrArg φ hac
    have hz : φ ((2:ℤ)^p) = 0 := by
      change (((2:ℤ)^p:ℤ) : ZMod (2^p)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rw [map_add, map_mul, map_mul, hz, mul_zero, add_zero, map_one] at hy
    change IsUnit (φ.mapMatrix D).det
    rw [← RingHom.map_det]
    exact isUnit_iff_exists_inv.mpr ⟨φ a,by rw [mul_comm]; exact hy⟩
  let X := U.map φ * (D.map φ)⁻¹
  refine ⟨f,X,?_,(fits_iff _ X A).mpr ?_⟩
  · intro i
    funext j
    exact congrArg (fun B => B i j) (Matrix.mul_nonsing_inv _ hu)
  · let C := (2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A
    have hcu : (C * U).map φ = 0 := by
      ext i j
      change (((C * U) i j : ℤ) : ZMod (2^p)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have he : (C * U) i j = (2:ℤ)^b * v j i + ∑ l, A i l * v j l := by
        unfold C
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        rfl
      rw [he, Nat.cast_pow, Nat.cast_ofNat]
      exact hv j i
    rw [Nat.cast_pow, Nat.cast_ofNat]
    change C.map φ * (U.map φ * (D.map φ)⁻¹) = 0
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hcu, Matrix.zero_mul]

/-- A normalized modular solution already detects k independent directions. -/
theorem smith_of_fits (b q : ℕ) (hpos : 0 < b+q)
    (X : Fin n → Vec (b+q) k) (f : Fin k → Fin n)
    (hnorm : ∀ i, X (f i) = (1 : Matrix (Fin k) (Fin k) (ZMod (2^(b+q)))) i)
    (A : Matrix (Fin n) (Fin n) ℤ) (h : fits (2^b) X A) :
    k ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) := by
  let p := b+q
  let Y := Matrix.of (fun i l => ((X i l).val : ℤ))
  let C := (2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A
  let φ := Int.castRingHom (ZMod (2^p))
  have hy : Y.map φ = Matrix.of X := by
    ext i l
    simp [Y,φ,p]
  have hz : (C * Y).map φ = 0 := by
    rw [Matrix.map_mul, hy]
    have h' := (fits_iff (2^b) (Matrix.of X) A).mp h
    rw [Nat.cast_pow, Nat.cast_ofNat] at h'
    exact h'
  have hunit (i j : Fin k) : Y (f i) j = (1 : Matrix (Fin k) (Fin k) ℤ) i j := by
    simp only [Y, Matrix.of_apply, hnorm, Matrix.one_apply]
    by_cases h : i = j
    · have ht : 1 < 2^p := one_lt_pow₀ (by decide) hpos.ne'
      have hv : (1 : ZMod (2^p)).val = 1 := by
        simpa using ZMod.val_natCast_of_lt ht
      simp [h, show (1 : ZMod (2^(b+q))).val = 1 from hv]
    · simp [h]
  refine (smithCount_iff_frame _ _ _).mpr ⟨(fun a i => Y i a), ?_, ?_⟩
  · intro a i
    have hd : (((C * Y) i a : ℤ) : ZMod (2^p)) = 0 :=
      congrArg (fun B => B i a) hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat] at hd
    exact hd
  · let X₂ := Y.map (Int.castRingHom (ZMod 2))
    have hf (x : Fin k → ZMod 2) (i : Fin k) :
        (X₂ *ᵥ x) (f i) = x i := by
      simp [Matrix.mulVec_apply_eq_sum, X₂, hunit, Matrix.one_apply, ite_mul]
    apply (Matrix.mulVec_injective_iff (M:=X₂)).mp
    intro x y hxy
    funext i
    rw [← hf x i, ← hf y i, hxy]

end ATG.Frames

