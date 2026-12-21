module

public import ATG.Model
public import ATG.PathWitness.Energy
public import ATG.PathWitness.Kernel

@[expose] public section

/-!
# Attainment on disjoint signed paths

A signed path family prescribes the actual residual, not just its norm.
The construction works for any positive grid denominator `d` and any
integer wrap spacing dividing `d^t`.
-/

namespace ATG

variable {n k t : ℕ}

/-- The raw rank constraint and the full signed residual are simultaneously
attainable. No assumption on the signs of distinct edges is needed. -/
theorem SignedPaths.realize {A : Matrix (Fin n) (Fin n) ℤ} (h : SignedPaths A k t)
    (d M : ℤ) (hd : 0 < d) (hM : M ∣ d^t) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid d Z ∧ Z.rank + k ≤ n ∧ error M Z K = Real.sqrt ((k : ℝ) * t) / (d : ℝ) ∧
      (∀ i j, (d : ℝ) * Z i j =
        ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ)) := by
  obtain ⟨K, hr⟩ := h.lift d M hM
  let C := d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K
  let Z := Matrix.of (fun i j => (C i j : ℝ) / (d : ℝ))
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  have hz (i j) : (d : ℝ) * Z i j = C i j := mul_div_cancel₀ _ hd'
  refine ⟨Z, K, fun i j => ⟨C i j, hz i j⟩, ?_, ?_, hz⟩
  · have hmat : (d : ℝ) • Z = C.map (fun z => (z : ℝ)) := Matrix.ext hz
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero hd'),
      hmat]
    exact hr
  · rw [scaled_error hd Z A K hz, h.energy, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast]

/-- Whenever the `k` chains fit, their combined error is `√(kt)/2^b`.
The wrap exponent can be any `q ≤ b t`. -/
theorem paths_upper (b q : ℕ) (hq : q ≤ b * t) (hn : k * (t+1) ≤ n) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank + k ≤ n ∧
      error ((2 : ℤ)^q) Z K = Real.sqrt ((k : ℝ) * t) / (2 : ℝ)^b := by
  obtain ⟨A, h⟩ := signedPaths_exists hn
  have hd : 0 < (2 : ℤ)^b := pow_pos (by decide) _
  have hM : (2 : ℤ)^q ∣ ((2 : ℤ)^b)^t := by
    rw [← pow_mul]
    exact pow_dvd_pow _ hq
  obtain ⟨Z, K, hg, hr, he, _⟩ := h.realize _ _ hd hM
  refine ⟨Z, K, hg, hr, ?_⟩
  simpa only [Int.cast_pow, Int.cast_ofNat] using he

end ATG
