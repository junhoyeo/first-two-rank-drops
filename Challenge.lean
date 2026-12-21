module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The First Two Rank Drops under a Norm Error and a Divisible Error

For an n by n matrix Z on the grid of mesh 1/d, where d = 2^b, impose a
rank constraint on Z over the reals. Measure absolute Frobenius error from
the identity only after subtracting 2^q times an arbitrary integer matrix K.
This distinction lets a rank-deficient Z have error less than one.

Write t = ceil(q/b), implemented by natural division (q+b-1)/b for b > 0.
For the first two rank losses k, the squared error times d² is at least
k min(t,d²). For positive b and q and n ≥ k, this value is the minimum
exactly when n ≥ k(t+1) or t ≥ d². Failure of an attainment criterion
does not give the exact minimum in the remaining dimensions.

For general k, a nonsingular decoded matrix forces cost at least kt.
At equality, the scaled residual consists of k disjoint signed paths.
The capped bound for arbitrary decoded matrices, its equality conditions,
and the first-loss limit in fixed dimension are stated separately below.
The statements also include the six-dimensional example from the article.

This module is an independent specification. The holes occur only on the
statement side of the comparison. The proofs are imported by Solution.
-/

@[expose] public section

namespace ATG

/-- Every entry of Z becomes an integer upon multiplication by d. -/
def Grid {n : ℕ} (d : ℤ) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ a : ℤ, (d : ℝ) * Z i j = a

/-- Absolute Frobenius error of the decoded matrix Z − M K from the identity. -/
noncomputable def error {n : ℕ} (M : ℤ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  Real.sqrt (∑ i, ∑ j,
    (Z i j - (M : ℝ) * (K i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j)^2)

/-- Attainable errors when the rank of the original Z is at most n − k.
The condition is written as rank + k ≤ n, so k > n gives the empty set. -/
def errors (n b q k : ℕ) : Set ℝ :=
  {e | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
    Grid ((2:ℤ)^b) Z ∧ Z.rank + k ≤ n ∧ error ((2:ℤ)^q) Z K = e}

/-- The whole support consists of k vertex-disjoint directed paths, each with
t edges labelled ±1. A single embedding enforces disjointness and simplicity. -/
def SignedPaths {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k t : ℕ) : Prop :=
  ∃ f : (Fin k × Fin (t+1)) ↪ Fin n,
    (∀ (r : Fin k) (j : Fin t), (A (f (r, Fin.castSucc j)) (f (r, Fin.succ j)))^2 = 1) ∧
    (∀ i l, A i l ≠ 0 → ∃ (r : Fin k) (j : Fin t),
      f (r, Fin.castSucc j) = i ∧ f (r, Fin.succ j) = l)

/-- Infimum of the errors for singular Z. It is attained for n positive. -/
noncomputable def first_error (n b q : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
    Grid ((2:ℤ)^b) Z ∧ Z.rank < n ∧ error ((2:ℤ)^q) Z K = e}

/-- Theorem A: if a path fits, the minimum for one lost rank is the cheaper
of a length-t path and deletion of one diagonal entry. -/
theorem first_rank_drop {n : ℕ} (b q : ℕ) (hb : 0 < b) (hq : 0 < q)
    (hn : (q+b-1)/b < n) :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2 : ℤ)^b) Z ∧ Z.rank < n ∧ error ((2 : ℤ)^q) Z K = e }
      (min 1 (Real.sqrt (↑((q+b-1)/b : ℕ) : ℝ) / (2 : ℝ)^b)) := by
  sorry

/-- Theorem B: rounding the total kq/b gives a lower bound capped at one. -/
theorem rank_loss_bound {n : ℕ} (b q k : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2 : ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    min 1 (Real.sqrt (↑((q*k+b-1)/b : ℕ) : ℝ) / (2 : ℝ)^b) ≤ error ((2 : ℤ)^q) Z K := by
  sorry

section
variable {n : ℕ}

/-- Theorem C: rounding q/b separately for each lost rank gives the
stronger bound min(1, √(kt)/d), with no nonsingularity assumption. -/
theorem path_bound (b q k : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + k ≤ n) :
    min 1 (Real.sqrt ((k:ℝ) * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b) ≤
      error ((2:ℤ)^q) Z K := by
  sorry

/-- For a single loss the cap is sharp precisely when the path fits or
the deletion cost is no larger than the path cost. -/
theorem first_rank_drop_iff (b q : ℕ) (hb : 0 < b) (hq : 0 < q) (hn : 0 < n) :
    IsLeast (errors n b q 1) (min 1 (Real.sqrt (↑((q+b-1)/b : ℕ) : ℝ) / (2:ℝ)^b)) ↔
      (2^b)^2 ≤ (q+b-1)/b ∨ (q+b-1)/b + 1 ≤ n := by
  sorry

/-- For at least two lost ranks the capped path bound is attained exactly
when the paths fit and their combined squared error is at most one. -/
theorem path_equality_iff (b q k : ℕ) (hb : 0 < b) (hq : 0 < q) (hk : 2 ≤ k) :
    IsLeast (errors n b q k)
      (min 1 (Real.sqrt ((k:ℝ) * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b)) ↔
      k*((q+b-1)/b) ≤ (2^b)^2 ∧ k*(((q+b-1)/b)+1) ≤ n := by
  sorry

/-- For at least two lost ranks, attaining the determinant bound additionally
requires that rounding the total agree with rounding each term separately. -/
theorem determinant_equality_iff (b q k : ℕ) (hb : 0 < b) (hq : 0 < q) (hk : 2 ≤ k) :
    IsLeast (errors n b q k)
      (min 1 (Real.sqrt (↑((q*k+b-1)/b : ℕ) : ℝ) / (2:ℝ)^b)) ↔
      (q*k+b-1)/b = k*((q+b-1)/b) ∧
      k*((q+b-1)/b) ≤ (2^b)^2 ∧ k*(((q+b-1)/b)+1) ≤ n := by
  sorry

/-- For nonsingular decoded matrices the path lower bound needs no cap.
Equality forces the entire scaled residual to be a union of signed paths.
The statement allows any natural t with bt < b + q. -/
theorem path_rigidity_real (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + k ≤ n)
    (hn : (Z - (2:ℝ)^q • K.map (fun z => (z:ℝ))).det ≠ 0) :
    Real.sqrt ((k:ℝ)*t) / (2:ℝ)^b ≤ error ((2:ℤ)^q) Z K ∧
    (error ((2:ℤ)^q) Z K = Real.sqrt ((k:ℝ)*t) / (2:ℝ)^b →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A k t ∧
        ∀ i j, (2:ℝ)^b * Z i j =
          (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ)) := by
  sorry

/-- At t = ceil(q/b), every such path system is realized and conversely:
the integral residual A has cost kt, dI + A is nonsingular, and some
integer wrap gives a raw matrix of rank at most n − k after rescaling. -/
theorem signedPaths_iff (b q k t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (hq : q ≤ b*t) (A : Matrix (Fin n) (Fin n) ℤ) :
    SignedPaths A k t ↔
      (∑ i,∑ j,(A i j)^2) = (k:ℤ)*t ∧
      ((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A).det ≠ 0 ∧
      ∃ K : Matrix (Fin n) (Fin n) ℤ,
        (((2:ℤ)^b • (1:Matrix (Fin n) (Fin n) ℤ) + A +
          ((2:ℤ)^b * (2:ℤ)^q) • K).map (fun z => (z:ℝ))).rank + k ≤ n := by
  sorry

/-- Theorem 10: the lower bound for two lost ranks uses two deletion costs
as the cap, even when the decoded matrix is singular. -/
theorem second_rank_bound (b q : ℕ) (hb : 0 < b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + 2 ≤ n) :
    Real.sqrt (2 * (↑(min ((q+b-1)/b) ((2^b)^2) : ℕ) : ℝ)) / (2:ℝ)^b ≤
      error ((2:ℤ)^q) Z K := by
  sorry

/-- Below the two-deletion cost, equality for a feasible pair is equivalent
to its entire scaled residual being two disjoint signed paths. -/
theorem second_rank_paths_iff (b q : ℕ) (hb : 0 < b) (ht : (q+b-1)/b < (2^b)^2)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank + 2 ≤ n) :
    error ((2:ℤ)^q) Z K = Real.sqrt (2 * (↑((q+b-1)/b : ℕ) : ℝ)) / (2:ℝ)^b ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, SignedPaths A 2 ((q+b-1)/b) ∧
        ∀ i j, (2:ℝ)^b * Z i j =
          (((2:ℤ)^b • (1 : Matrix (Fin n) (Fin n) ℤ) + A + ((2:ℤ)^b*2^q) • K) i j : ℝ) := by
  sorry

/-- For two lost ranks the lower bound is attained precisely when two
paths fit or two deletions cost no more than two paths. -/
theorem second_rank_drop (b q : ℕ) (hb : 0 < b) (hq : 0 < q) (hn : 2 ≤ n) :
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank + 2 ≤ n ∧ error ((2:ℤ)^q) Z K = e}
      (Real.sqrt (2 * (↑(min ((q+b-1)/b) ((2^b)^2) : ℕ) : ℝ)) / (2:ℝ)^b) ↔
      2*(((q+b-1)/b)+1) ≤ n ∨ (2^b)^2 ≤ (q+b-1)/b := by
  sorry

end

/-- At n = 6, b = 2 and q = 3, the minimum for a loss of two ranks is
1/2, strictly above the rounded determinant bound √3/4. -/
theorem six_exact :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin 6) (Fin 6) ℝ, ∃ K : Matrix (Fin 6) (Fin 6) ℤ,
      Grid 4 Z ∧ Z.rank ≤ 4 ∧ error 8 Z K = e } ((1 : ℝ) / 2) := by
  sorry

/-- In each positive dimension the infimum for the first loss is a minimum. -/
theorem first_error_isLeast {n : ℕ} (b q : ℕ) (hn : 0 < n) :
    IsLeast {e : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank < n ∧ error ((2:ℤ)^q) Z K = e} (first_error n b q) := by
  sorry

open Filter Topology Asymptotics

/-- Theorem 9: for fixed n > 0 and natural r, the first-loss minimum at
q = b(n−1)+r tends to min(1, √n ((2^r)^(1/n) − 1)). -/
theorem small_limit {n : ℕ} (r : ℕ) (hn : 0 < n) :
    Tendsto (fun b : ℕ => first_error n b (b*(n-1)+r)) atTop
      (𝓝 (min 1 (Real.sqrt n * (((2:ℝ)^r)^((n:ℝ)⁻¹) - 1)))) := by
  sorry

/-- The squared first-loss minimum approaches its limit with an error
of order at most 1/√d, including the transition to the cap. -/
theorem small_rate_capped {n : ℕ} (r : ℕ) (hn : 0 < n) :
    (fun b : ℕ => first_error n b (b*(n-1)+r)^2 -
      min 1 ((n:ℝ) * (((2:ℝ)^r)^((n:ℝ)⁻¹) - 1)^2))
      =O[atTop] (fun b : ℕ => (Real.sqrt ((2:ℝ)^b))⁻¹) := by
  sorry

/-- At n = 2 and q = b+1 the remainder for squared error is O(1/d). -/
theorem small_two_rate :
    (fun b : ℕ => first_error 2 b (b+1)^2 - 2*(Real.sqrt 2 - 1)^2)
      =O[atTop] (fun b : ℕ => ((2:ℝ)^b)⁻¹) := by
  sorry

end ATG
