module

public import ATG.SmallSearch.Prune

@[expose] public section

/-!
# Exact finite search for the first loss in small dimensions

The search uses the residual B, so the decoded integral block X in
the statement is 2^b I+B. Only its off-diagonal entries affect
connectivity. The integer cofactor test, the determinant-multiplier
bound and the centered search ball are all included.
-/

namespace ATG
open Matrix Support

namespace SmallSearch

/-- The connected residuals that pass the entirely integral test. -/
def candidate {s : ℕ} (b q : ℕ) (B : Matrix (Fin s) (Fin s) ℤ) : Prop :=
  Connected B ∧ cost B < ((2:ℕ)^b)^2 ∧
    ∃ j : ℕ, 0 < j ∧ (shifted b B).det = (j:ℤ) * 2^(b+q) ∧
      (∃ i l, ¬ (2:ℤ)^(1+j.factorization 2) ∣ (shifted b B).adjugate i l) ∧
      pruned b q j B

/-- Deletion and the costs of the admissible connected blocks. -/
def costs (n b q : ℕ) : Set ℕ :=
  {m | m = ((2:ℕ)^b)^2 ∨ ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧
    ∃ B : Matrix (Fin s) (Fin s) ℤ, candidate b q B ∧ cost B = m}

/-- Even before the cofactor checks, every residual entry lies in a finite
integer interval; the search over blocks of a fixed order is finite. -/
theorem candidates_finite (s b q : ℕ) :
    {B : Matrix (Fin s) (Fin s) ℤ | candidate b q B}.Finite := by
  let d := (2:ℕ)^b
  let I := Set.Icc (-(d:ℤ)) (d:ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  have hr : (Set.univ.pi (fun _ : Fin s => I)).Finite := Set.Finite.pi fun _ => hI
  have hm : (Set.univ.pi (fun _ : Fin s => Set.univ.pi (fun _ : Fin s => I))).Finite :=
    Set.Finite.pi fun _ => hr
  apply (hm.image Matrix.of).subset
  intro B hB
  refine ⟨fun i j => B i j, ?_, rfl⟩
  intro i _ j _
  have hrow : (∑ l, (B i l).natAbs^2) ≤ cost B :=
    Finset.single_le_sum (f := fun k => ∑ l, (B k l).natAbs^2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hentry : (B i j).natAbs^2 ≤ ∑ l, (B i l).natAbs^2 :=
    Finset.single_le_sum (f := fun l => (B i l).natAbs^2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hsmall : (B i j).natAbs^2 < d^2 := (hentry.trans hrow).trans_lt hB.2.1
  have hlt : (B i j).natAbs < d := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsmall
  exact Set.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hlt.le))

theorem costs_finite (n b q : ℕ) : (costs n b q).Finite := by
  apply (Set.finite_Iic (((2:ℕ)^b)^2)).subset
  rintro m (rfl | ⟨s,_,_,B,hB,rfl⟩)
  · exact Set.mem_Iic.mpr le_rfl
  · exact Set.mem_Iic.mpr hB.2.1.le

theorem candidate_smith {s : ℕ} (b q : ℕ) (B : Matrix (Fin s) (Fin s) ℤ)
    (h : candidate b q B) : 1 ≤ smithCount (b+q) (shifted b B) := by
  obtain ⟨_,_,j,hj,hd,ho,_⟩ := h
  apply (smith_cofactor_iff _ _ _).mpr ⟨j,hj,hd,ho⟩
  rw [hd]
  positivity

theorem extract {n : ℕ} (b q : ℕ) (hq : 0 < q) (hnq : b*n ≤ b+q)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : 1 ≤ smithCount (b+q) (shifted b A))
    (hm : cost A < ((2:ℕ)^b)^2) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧ ∃ B : Matrix (Fin s) (Fin s) ℤ,
      candidate b q B ∧ cost B ≤ cost A := by
  obtain ⟨s,hs,hsn,B,hc,hB,hle⟩ := small_component b q A hA
  have hcost := hle.trans_lt hm
  have hpos : 0 < (shifted b B).det :=
    shifted_det_pos _ (by positivity) B (by exact_mod_cast hcost)
  obtain ⟨j,hj,hd,ho⟩ := (smith_cofactor_iff _ _ hpos).mp hB
  have hp := prune b q j hs ((Nat.mul_le_mul_left b hsn).trans hnq) hj B hcost hd
  exact ⟨s,size_two b q j hs hq hj B hp,hsn,B,⟨hc,hcost,j,hj,hd,ho,hp⟩,hle⟩

end SmallSearch

open SmallSearch

/-- The exact minimum is obtained from deletion and the connected blocks
which pass the cofactor and centered-ball tests. -/
theorem small_search {n : ℕ} (b q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hnq : b*n ≤ b+q) :
    ∃ m : ℕ, IsLeast (SmallSearch.costs n b q) m ∧
      ((2:ℝ)^b)^2 * first_error n b q ^ 2 = m := by
  obtain ⟨m,hmin,hm,he⟩ := SmallSearch.minimum b q hn
  refine ⟨m,⟨?_,?_⟩,he⟩
  · rcases hm.eq_or_lt with hm | hm
    · exact Or.inl hm
    · obtain ⟨A,hA,rfl⟩ := hmin.1
      obtain ⟨s,hs,hsn,B,hB,hle⟩ := extract b q hq hnq A hA hm
      obtain ⟨C,hC,hcost⟩ := small_pad b q hsn B (candidate_smith b q B hB)
      have hminB := hmin.2 (show cost B ∈ feasible n b q from ⟨C,hC,hcost⟩)
      exact Or.inr ⟨s,hs,hsn,B,hB,hle.antisymm hminB⟩
  · rintro k (rfl | ⟨s,_,hsn,B,hB,rfl⟩)
    · exact hm
    · obtain ⟨C,hC,hcost⟩ := small_pad b q hsn B (candidate_smith b q B hB)
      exact hmin.2 ⟨C,hC,hcost⟩

/-- Integral strengthening of the determinant exclusion, rounded up and
capped at the cost of deleting one diagonal entry. -/
theorem small_discrete {n : ℕ} (b q : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hq : 0 < q) (hnq : b*n ≤ b+q) :
    (↑(min (((2:ℕ)^b)^2) ⌈small_discrete_value b q n⌉₊) : ℝ) ≤
      ((2:ℝ)^b)^2 * first_error n b q ^ 2 := by
  obtain ⟨m,hmin,he⟩ := small_search b q hn hq hnq
  rw [he, Nat.cast_le]
  rcases hmin.1 with h | ⟨s,hs,hsn,B,⟨hc,_,j,hj,hd,_,_⟩,rfl⟩
  · rw [h]
    exact min_le_left _ _
  · let : NeZero s := ⟨by omega⟩
    refine (min_le_right _ _).trans (small_discrete_block b q n hb
      (by simpa using hsn : Fintype.card (Fin s) ≤ n) hnq B hc ?_)
    change (2:ℤ)^(b+q) ≤ |(shifted b B).det|
    rw [hd, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj)

end ATG

