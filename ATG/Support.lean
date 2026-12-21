module

public import ATG.Support.Tree
public import ATG.MinorLift
public import ATG.Smith.Determinant
public import ATG.Paths.Unit

@[expose] public section

/-!
# Cost of a connected support component

Let h be the binary dimension of the integral kernel modulo 2^(b+q).
For a nonsingular decoded block the squared grid cost is at least h*t.
A nonempty block at equality has h = 1 and at most one unit step per
row. The path argument then recovers the ordering of the signed path.
-/

namespace ATG.Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem strict_cost (b q t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (A : Matrix ι ι ℤ) (hc : Connected A)
    (hn : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0)
    (hv : Fintype.card ι ≤ cost A) :
    smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A) * t < cost A := by
  let C := (2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A
  let h := smithCount (b+q) C
  have hd : 2 ≤ (2:ℤ)^b := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hb
  have hlt := det_strict hc _ hd hn hv
  have hdiv := smithCount_dvd_det (b+q) C
  have hmin : (2:ℤ)^((b+q)*h) ≤ |C.det| :=
    Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hdiv)
  have hpow := hmin.trans_lt hlt
  rw [← pow_mul, ← pow_succ'] at hpow
  have hexp : (b+q)*h < b*cost A + 1 := by
    by_contra! he
    exact hpow.not_ge (pow_le_pow_right₀ (by decide) he)
  change h * t < _
  by_cases hz : h = 0
  · rw [hz,zero_mul]
    exact (Fintype.card_pos_iff.mpr inferInstance).trans_le hv
  have hprod := Nat.mul_lt_mul_of_pos_right ht (Nat.pos_of_ne_zero hz)
  rw [mul_assoc b t h, mul_comm t h] at hprod
  exact Nat.lt_of_mul_lt_mul_left (by omega : b * (h*t) < b * cost A)

theorem component_cost (b q t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (A : Matrix ι ι ℤ) (hc : Connected A)
    (hn : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0) :
    let h := smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)
    h*t ≤ cost A ∧ (cost A = h*t → (0 < cost A → h = 1) ∧
      ∀ i, (∑ j, (A i j)^2) ≤ 1) := by
  let C := (2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A
  intro h
  by_cases hv : Fintype.card ι ≤ cost A
  · have hlt := strict_cost b q t hb ht A hc hn hv
    exact ⟨hlt.le,fun he => (hlt.ne he.symm).elim⟩
  have hv' := lt_of_not_ge hv
  have hd : 2 ≤ (2:ℤ)^b := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hb
  have hsize := (tree_cost hc hv').1
  have hdet := tree_det hc hv' _ hd
  have hall := tree_minors hc hv' _ hd
  have hbound := minor_lift_bound C b q t h hb ht le_rfl hdet hall
  rw [Nat.mul_add, Nat.mul_one] at hbound
  by_cases hz : h = 0
  · rw [hz,zero_mul]
    refine ⟨Nat.zero_le _,fun he => ⟨by omega,?_⟩⟩
    intro i
    have hrow := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∑ j, (A i j)^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
    rw [← cast_cost, he] at hrow
    omega
  refine ⟨by omega,fun he => ?_⟩
  have h1 : h = 1 := by omega
  rw [h1,one_mul] at he
  obtain ⟨r,c,hu⟩ := minor_lift_unit C b q t hb ht h1.ge hdet hall (by omega)
  exact ⟨fun _ => h1,unit_rows hc hv' _ hd t he r c hu⟩

/-- Connected-block estimate in the integer energy convention of the rank model. -/
theorem component (b q t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (A : Matrix ι ι ℤ) (hc : Connected A)
    (hn : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0) :
    let h := smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A)
    (↑(h*t) : ℤ) ≤ ∑ i, ∑ j, (A i j)^2 ∧
      ((∑ i, ∑ j, (A i j)^2) = (↑(h*t) : ℤ) → ∀ i, (∑ j, (A i j)^2) ≤ 1) := by
  intro h
  obtain ⟨hle,he⟩ := component_cost b q t hb ht A hc hn
  rw [← cast_cost]
  exact ⟨Int.ofNat_le.mpr hle,fun hs => (he (Int.ofNat_inj.mp hs)).2⟩

/-- Rigidity of a positive-cost connected component at the lower bound.
The ordering is bijective onto all the vertices, and its consecutive
pairs are precisely the nonzero entries of the error. -/
theorem component_path (b q t : ℕ) (hb : 0 < b) (ht : b*t < b+q)
    (A : Matrix ι ι ℤ) (hc : Connected A)
    (hn : ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A).det ≠ 0)
    (hp : 0 < cost A)
    (he : cost A = smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A) * t) :
    smithCount (b+q) ((2 : ℤ)^b • (1 : Matrix ι ι ℤ) + A) = 1 ∧
      ∃ f : Fin (t+1) ≃ ι,
        (∀ j : Fin t, (A (f j.castSucc) (f j.succ))^2 = 1) ∧
        (∀ i l, A i l ≠ 0 → ∃ j : Fin t, f j.castSucc = i ∧ f j.succ = l) := by
  have hv : cost A < Fintype.card ι :=
    lt_of_not_ge fun h => (strict_cost b q t hb ht A hc hn h).ne he.symm
  obtain ⟨h₁,hrow⟩ := (component_cost b q t hb ht A hc hn).2 he
  have hh := h₁ hp
  rw [hh,one_mul] at he
  have hm : (∑ i, ∑ j, (A i j)^2) = ((1:ℕ):ℤ) * t := by
    rw [← cast_cost,he,Nat.cast_one,one_mul]
  obtain ⟨g,hg,hs⟩ := unit_paths b q 1 t hb ht A hh.ge hrow hm
  let f : Fin (t+1) → ι := fun j => g (0,j)
  have hin : Function.Injective f := fun _ _ hij => (Prod.mk.inj (g.injective hij)).2
  have hcard : Fintype.card (Fin (t+1)) = Fintype.card ι := by
    rw [Fintype.card_fin, ← he]
    exact (tree_cost hc hv).1
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hin,hcard⟩)
  refine ⟨hh,e,hg 0,?_⟩
  intro i l hil
  obtain ⟨r,j,hj,hj'⟩ := hs i l hil
  rw [Subsingleton.elim r 0] at hj hj'
  exact ⟨j,hj,hj'⟩

end ATG.Support
