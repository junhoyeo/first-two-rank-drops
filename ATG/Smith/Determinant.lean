module

public import ATG.Smith.Frame
public import ATG.Multiplicity

@[expose] public section

/-! Every liftable dimension contributes one full power of the modulus. -/

namespace ATG

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem smithCount_dvd_det (p : ℕ) (C : Matrix ι ι ℤ) :
    (2 : ℤ)^(p * smithCount p C) ∣ C.det := by
  obtain ⟨K,hK⟩ := smith_exists_lift p C _ le_rfl
  let e := Fintype.equivFin ι
  rw [pow_mul, ← Matrix.det_reindex_self e C]
  apply dvd_pow_rank _ (K.reindex e e)
  have heq :
      (C.reindex e e + (2 : ℤ)^p • K.reindex e e).map (fun z => (z : ℝ)) =
      ((C + (2 : ℤ)^p • K).map (fun z => (z : ℝ))).reindex e e := by
    ext i j
    rfl
  rw [heq, Matrix.rank_reindex]
  exact hK

end ATG
