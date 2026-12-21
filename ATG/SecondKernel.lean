module

public import ATG.SecondKernel.Integral
public import ATG.SecondKernel.Bit
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The singular direction over characteristic-zero fields

Under the energy bound the decoded matrix has a one-dimensional kernel
complementary to its image. The latter is precisely the hyperplane killed
by the primitive left kernel row.
-/

namespace ATG.Second

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem field_split {F : Type*} [Field F] (C : Matrix ι ι F)
    (u v : ι → F) (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* C = 0) (hr : C *ᵥ u = 0)
    (hn : (C + vecMulVec u v).det ≠ 0) :
    C.rank + 1 = Fintype.card ι ∧
    IsCompl (LinearMap.ker C.mulVecLin) (LinearMap.range C.mulVecLin) ∧
    (∀ x, x ∈ LinearMap.range C.mulVecLin ↔ v ⬝ᵥ x = 0) ∧
    (∀ x, x ∈ LinearMap.ker C.mulVecLin ↔ ∃ a : F, x = a • u) := by
  let B := C + vecMulVec u v
  have hi : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hn
  have hs : Function.Surjective B.mulVecLin := LinearMap.surjective_of_injective hi
  have hzero (x : ι → F) (hx : C *ᵥ x = 0) (hv : v ⬝ᵥ x = 0) : x = 0 := by
    apply hi
    rw [map_zero, Matrix.mulVecLin_apply]
    unfold B
    rw [add_mulVec, outer_apply, hx, hv, zero_smul, add_zero]
  have hmem (x) : x ∈ LinearMap.range C.mulVecLin ↔ v ⬝ᵥ x = 0 := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, dotProduct_mulVec, hl, zero_dotProduct]
    · intro hx
      obtain ⟨y, hy⟩ := hs x
      change (C + vecMulVec u v) *ᵥ y = x at hy
      rw [add_mulVec, outer_apply] at hy
      rw [← hy, dotProduct_add, dotProduct_mulVec, hl, zero_dotProduct, zero_add,
        dotProduct_smul, smul_eq_mul] at hx
      rw [(mul_eq_zero.mp hx).resolve_right hc, zero_smul, add_zero] at hy
      exact ⟨y, hy⟩
  have hker (x) : x ∈ LinearMap.ker C.mulVecLin ↔ ∃ a : F, x = a • u := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      refine ⟨(v ⬝ᵥ x) / (v ⬝ᵥ u), sub_eq_zero.mp (hzero _ ?_ ?_)⟩
      · rw [mulVec_sub, Matrix.mulVec_smul, hx, hr, smul_zero, sub_zero]
      · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, hr, smul_zero]
  refine ⟨?_, ?_, hmem, hker⟩
  · have hk : LinearMap.ker C.mulVecLin ≠ ⊥ := by
      intro h
      have hu : u ∈ LinearMap.ker C.mulVecLin := LinearMap.mem_ker.mpr hr
      rw [h, Submodule.mem_bot] at hu
      simp [hu] at hc
    have hdim := C.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hdim
    have hle : C.rank + 1 ≤ Fintype.card ι :=
      (Nat.add_le_add_left (Submodule.one_le_finrank_iff.mpr hk) _).trans hdim.le
    have hadd (D : Matrix ι ι F) : (C+D).rank ≤ C.rank + D.rank := by
      unfold Matrix.rank
      rw [Matrix.mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    exact le_antisymm hle ((Matrix.rank_of_det_ne_zero hn).symm.le.trans
      ((hadd _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le u v) _)))
  · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    refine ⟨fun x hx hy => hzero x (LinearMap.mem_ker.mp hx) ((hmem x).mp hy), ?_⟩
    intro x
    obtain ⟨y, hy⟩ := hs x
    change (C + vecMulVec u v) *ᵥ y = x at hy
    rw [add_mulVec, outer_apply, add_comm] at hy
    exact Submodule.mem_sup.mpr ⟨_, (hker _).mpr ⟨_,rfl⟩, _, ⟨y,rfl⟩, hy⟩

/-- The primitive kernel pair splits the ambient space over ℚ, ℝ or ℂ. -/
theorem kernel_split (F : Type*) [Field F] [CharZero F] (d : ℤ) (A : Matrix ι ι ℤ)
    (hm : (∑ i, ∑ j, (A i j)^2) < 2*d^2) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hl : v ᵥ* (d • (1: Matrix ι ι ℤ) + A) = 0)
    (hr : (d • (1: Matrix ι ι ℤ) + A) *ᵥ u = 0) :
    let C := (d • (1: Matrix ι ι ℤ) + A).map (fun z => (z:F))
    C.rank + 1 = Fintype.card ι ∧
    IsCompl (LinearMap.ker C.mulVecLin) (LinearMap.range C.mulVecLin) ∧
    (∀ x, x ∈ LinearMap.range C.mulVecLin ↔ (fun i => (v i:F)) ⬝ᵥ x = 0) ∧
    (∀ x, x ∈ LinearMap.ker C.mulVecLin ↔ ∃ a : F, x = a • (fun i => (u i:F))) := by
  let B := d • (1: Matrix ι ι ℤ) + A
  let f := Int.castRingHom F
  apply field_split (B.map f) (f ∘ u) (f ∘ v)
  · rw [← f.map_dotProduct]
    exact Int.cast_ne_zero.mpr hc
  · funext i
    rw [← f.map_vecMul, show v ᵥ* B = 0 from hl]
    simp
  · funext i
    rw [← f.map_mulVec, show B *ᵥ u = 0 from hr]
    simp
  · have h : B.map f + vecMulVec (f ∘ u) (f ∘ v) = (B + vecMulVec u v).map f := by
      ext i j
      simp [vecMulVec_apply]
    rw [h]
    change ((B + vecMulVec u v).map (fun z => (z:F))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr (modified_det d A hm u v hc hl)

end ATG.Second
