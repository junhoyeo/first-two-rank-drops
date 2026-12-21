module

public import ATG.Paths.Two
public import ATG.Smith.Detect
public import ATG.PathWitness

@[expose] public section

/-!
# Equality and dimension in the first two regimes

The first two full energy levels force disjoint signed paths without a
hypothesis on the decoded determinant or an upper bound on the error.
-/

namespace ATG

variable {n : ℕ}

/-- For t = 1 or 2, equality forces k disjoint paths even if the decoded
matrix was not assumed nonsingular. -/
theorem short_paths (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (hshort : t = 1 ∨ t = 2) (A K : Matrix (Fin n) (Fin n) ℤ)
    (hr : (((2 : ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A +
      ((2 : ℤ)^b * (2 : ℤ)^q) • K).map (fun z => (z : ℝ))).rank + k ≤ n)
    (he : (∑ i, ∑ j, (A i j)^2) = (k:ℤ)*t) :
    SignedPaths A k t := by
  have hs := smithCount_bound (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) K
  rw [Fintype.card_fin, pow_add] at hs
  have hk : k ≤ smithCount (b+q) ((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A) :=
    by omega
  apply unit_paths b q k t hb ht A hk _ he
  rcases hshort with rfl | rfl
  · exact Paths.one_level_rows A (by omega) hk (by simpa using he)
  · exact Paths.two_level_rows A hb (by omega) hk (by simpa using he)

/-- An optimal real pair in the one- or two-step regime has exactly the
signed residual prescribed by the path family. -/
theorem short_paths_real (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (hshort : t = 1 ∨ t = 2) (Z : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℤ) (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + k ≤ n)
    (he : error ((2:ℤ)^q) Z K = Real.sqrt ((k:ℝ) * t) / (2:ℝ)^b) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A k t ∧
      ∀ i j, (2:ℝ)^b * Z i j =
        (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ) := by
  let d := (2:ℤ)^b
  let M := (2:ℤ)^q
  let C := Matrix.of fun i j => Classical.choose (hg i j)
  let A := C - (d*M) • K - d • (1 : Matrix (Fin n) (Fin n) ℤ)
  have h (i j) : (d:ℝ) * Z i j =
      ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K) i j : ℝ) := by
    simp only [A, add_sub_cancel, sub_add_cancel]
    exact Classical.choose_spec (hg i j)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨A, short_paths b q k t hb ht hshort A K ?_ ?_, ?_⟩
  · have hm : (d:ℝ) • Z =
        (d • (1 : Matrix (Fin n) (Fin n) ℤ) + A + (d*M) • K).map (fun z => (z:ℝ)) :=
      Matrix.ext h
    rw [← hm, Matrix.rank_smul_of_mem_nonZeroDivisors Z
      (mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hd.ne'))]
    exact hr
  · have hsq := (scaled_error hd Z A K h).symm.trans he
    simp only [d, Int.cast_pow, Int.cast_ofNat] at hsq
    have hs := (div_left_inj' (by positivity : (2:ℝ)^b ≠ 0)).mp hsq
    have hn : 0 ≤ ∑ i, ∑ j, (A i j)^2 := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq := congrArg (fun x : ℝ => x^2) hs
    have hn' : (0:ℝ) ≤ ↑(∑ i, ∑ j, (A i j)^2) := by exact_mod_cast hn
    rw [Real.sq_sqrt hn', Real.sq_sqrt (by positivity)] at heq
    exact_mod_cast heq
  · intro i j
    simpa only [d, M, Int.cast_pow, Int.cast_ofNat] using h i j

/-- In these two regimes the optimal uncapped error is attainable if and
only if all vertices of the prescribed paths fit. -/
theorem short_threshold_iff (n b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (hq : q ≤ b*t) (hshort : t = 1 ∨ t = 2) :
    (∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank + k ≤ n ∧
      error ((2:ℤ)^q) Z K = Real.sqrt ((k:ℝ) * t) / (2:ℝ)^b) ↔ k * (t+1) ≤ n := by
  constructor
  · rintro ⟨Z,K,hg,hr,he⟩
    obtain ⟨_, hp, _⟩ := short_paths_real b q k t hb ht hshort Z K hg hr he
    exact hp.dimension
  · exact paths_upper b q hq

end ATG
