module

public import ATG.Second.Accounting
public import ATG.SecondEnergy

@[expose] public section

/-!
# Recover the two spectral inputs from characteristic polynomial and rank data
-/

namespace ATG.Second

open Polynomial Finset Module Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The characteristic factorization for a removed eigenline and
one maximal cyclic summand. The polynomial D is the quotient characteristic
polynomial, not merely its annihilator. -/
structure MatrixCyclicData (A : Matrix ι ι ℤ) (b : ℕ) (g h D : ℤ[X]) : Prop where
  mg : g.Monic
  mh : h.Monic
  md : D.Monic
  characteristic : A.charpoly = (X-C (-(2 : ℤ)^b)) * (g*D)
  dvd : h ∣ g
  deg : g.natDegree + h.natDegree ≤ (A.map (fun z => (z : ℝ))).rank + 1
  nullity : ∀ (l : ℕ) (f : ℤ[X]), f.Monic → f.eval 0 ≠ 0 → D = X^l * f →
    finrank ℝ (LinearMap.ker (A.map (fun z => (z : ℝ))-1).mulVecLin) ≤
      (if g.eval 1 = 0 then 1 else 0) + f.natDegree

theorem MatrixCyclicData.cost {A : Matrix ι ι ℤ} {b S : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D)
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = (S : ℝ) + ((2 : ℝ)^b)^2) :
    rootCost g ≤ S := by
  apply cost_remainder A ((2 : ℤ)^b) _ g D data.mg data.md data.characteristic
  simpa using hS

theorem MatrixCyclicData.kernel {A : Matrix ι ι ℤ} {b : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D) :
    (finrank ℝ (LinearMap.ker (A.map (fun z => (z : ℝ))-1).mulVecLin) : ℝ) ≤
      rootCost D + (if g.eval 1 = 0 then 1 else 0) := by
  obtain ⟨l,f,hf,h0,he,_⟩ := strip_root D data.md 0
  simp only [map_zero,sub_zero] at he
  have hn := data.nullity l f hf h0 he
  have hr := (residual_bounds (l := l) hf h0).1
  rw [he]
  by_cases h : g.eval 1 = 0 <;> simp only [h,ite_true,ite_false] at hn ⊢
  all_goals
    have h' := Nat.cast_le (α := ℝ) |>.mpr hn
    push_cast at h'
    linarith

theorem MatrixCyclicData.exceptional {A : Matrix ι ι ℤ} {b S : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D) (hb : 0 < b)
    (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (he : A.map (fun z => (z : ℝ)) *ᵥ x = (-((2 : ℝ)^b)) • x)
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = (S : ℝ) + ((2 : ℝ)^b)^2) :
    ExceptionalData b S g h := by
  constructor
  · exact natDegree_le_of_dvd data.dvd data.mg.ne_zero
  · have h' := estimate_rank A x hx _ _ (one_lt_pow₀ (by norm_num) hb.ne') he hS
    have h'' := Nat.cast_le (α := ℝ) |>.mpr data.deg
    push_cast at h''
    linarith
  · intro l f hf _ hf'
    have hd : f ∣ h := by rw [hf']; exact dvd_mul_left _ _
    exact (cost_dvd hf data.mg (hd.trans data.dvd)).trans (data.cost hS)

/-- An upper estimate is needed only on traces consistent with the
two bounds supplied by the spectral defect calculation. -/
theorem MatrixCyclicData.main {A : Matrix ι ι ℤ} {b S : ℕ} {g h D : ℤ[X]}
    (data : MatrixCyclicData A b g h D)
    (hS : (∑ i, ∑ j, (A i j : ℝ)^2) = (S : ℝ) + ((2 : ℝ)^b)^2)
    (hdeg : g.natDegree ≤ S+1)
    (hD : rootCost D ≤ (S : ℝ)+1-g.natDegree)
    (hunit : S+1 = g.natDegree → ∀ i, ‖rootsAt g i‖ ≤ 1)
    (htrace : ∀ (δ χ T : ℝ), 3 ≤ b → 0 < δ → δ = (S : ℝ)+1-g.natDegree → χ ≤ 1 →
      T ≤ (2 : ℝ)^b + A.trace + δ - χ →
      (finrank ℝ (LinearMap.ker (A.map (fun z => (z : ℝ))-1).mulVecLin) : ℝ) ≤ δ+χ →
      T ≤ (2 : ℝ)^b + δ + 4/3*(4*δ + Real.log ((2 : ℝ)^b)) + 1/3) :
    MainData b S g := by
  refine ⟨hdeg,?_⟩
  intro l z f hf _ hf1 he
  have hd : f ∣ g := by
    rw [he]
    exact (dvd_mul_left f ((X-1)^z)).trans (dvd_mul_left _ _)
  refine ⟨(cost_dvd hf data.mg hd).trans (data.cost hS),
    fun hh => cost_unit_dvd hd data.mg (hunit hh),?_⟩
  intro hb hlt
  let δ : ℝ := ↑(S + 1 - g.natDegree : ℕ)
  have hδ : δ = (S : ℝ)+1-g.natDegree := by
    unfold δ
    rw [Nat.cast_sub hdeg, Nat.cast_add,Nat.cast_one]
  apply htrace δ (if g.eval 1 = 0 then 1 else 0) _ hb
    (by unfold δ; exact_mod_cast Nat.sub_pos_of_lt hlt) hδ (by split <;> norm_num)
  · have ht := trace_remainder A _ g D data.mg data.md data.characteristic l z f hf hf1 he
    push_cast at ht
    linarith
  · exact data.kernel.trans (add_le_add_left (hD.trans_eq hδ.symm) _)

end ATG.Second
