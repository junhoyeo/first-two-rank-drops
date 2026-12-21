module

public import ATG.RatePerturb.Reduction

@[expose] public section

/-!
# A uniformly bounded perturbation with odd cofactor

Binary column reduction gives a single correction that works for every
even scale. Only the dimension enters the bound on its size.
-/

namespace ATG

open Matrix RatePerturb

variable {n : ℕ}

private theorem shifted_cofactor (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (hb : ¬ Even B.det) (t : ℤ) (ht : Even t) :
    ∃ i j, Odd ((t • A + B * shift n).adjugate i j) := by
  let φ := Int.castRingHom (ZMod 2)
  have hφ : φ t = 0 := by
    change (t : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp ht
  have hB : (φ.mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (B.det : ZMod 2) ≠ 0
    intro he
    apply hb
    rw [even_iff_two_dvd]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
  have hz : φ.mapMatrix (t • A) = 0 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, hφ, zero_mul, Matrix.zero_apply]
  by_contra! h
  have he : φ.mapMatrix (t • A + B * shift n).adjugate = 0 := by
    ext i j
    change (((t • A + B * shift n).adjugate i j : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp (not_not.mp (Int.not_even_iff_odd.not.mpr (h i j)))
  rw [RingHom.map_adjugate, map_add, hz, zero_add, map_mul, adjugate_mul_distrib] at he
  have hc := congrArg (fun X => X * φ.mapMatrix B) he
  change ((φ.mapMatrix (shift n)).adjugate * (φ.mapMatrix B).adjugate) * φ.mapMatrix B =
    0 * φ.mapMatrix B at hc
  rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, zero_mul] at hc
  exact shift_odd hn ((smul_eq_zero.mp hc).resolve_left hB)

/-- Uniform quantitative strengthening of the even-scale perturbation.
One can take the dimensional constant to be `(n+1)^n`. -/
theorem rate_perturbation (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      ∀ H : ℝ, 0 ≤ H → (∀ i j, |(A i j : ℝ)| ≤ H) →
      ∃ J : Matrix (Fin n) (Fin n) ℤ, (∀ i j, |(J i j : ℝ)| ≤ c * H) ∧
        ∀ t : ℤ, Even t → (t • A + J).det = (t • A).det ∧
          ∃ i j, Odd ((t • A + J).adjugate i j) := by
  refine ⟨((n : ℝ) + 1)^n, by positivity, ?_⟩
  intro A ha H hH hA
  have hb : Bounded A H := by
    intro i j
    exact (hA i j).trans (le_mul_of_one_le_left hH (one_le_pow₀ (by simp)))
  obtain ⟨B,T,hodd,hB,ht,he⟩ := RatePerturb.reduce A H hH hb ha
  exact ⟨B * shift n, shift_bound B H hH hB,
    fun t h => ⟨shift_det A B T ht he t, shifted_cofactor hn A B hodd t h⟩⟩

end ATG
