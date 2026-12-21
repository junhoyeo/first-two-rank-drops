module

public import ATG.Second.Valuation

@[expose] public section

/-!
# Reduction of the singular case to spectral data

Here the inputs are finite-dimensional inequalities about two integral monic
polynomials. No inference from the rank of a matrix to these hypotheses is
assumed implicitly.
-/

namespace ATG.Second
open Polynomial Real Finset

theorem ceil_lt (b q : ℕ) (hb : 0 < b) :
    b*((q+b-1)/b) < b+q := by
  have h := Nat.mod_add_div (q+b-1) b
  omega

/-- The main spectral inputs concern the largest cyclic subspace after
discarding the eigenline at −d. The trace inequality is needed only for
d≥8 and strictly positive defect. -/
structure MainData (b S : ℕ) (g : ℤ[X]) : Prop where
  degree : g.natDegree ≤ S+1
  factor : ∀ (l z : ℕ) (f : ℤ[X]), f.Monic → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 →
    g = X^l * ((X-1)^z*f) →
    rootCost f ≤ S ∧
    (S+1 = g.natDegree → ∀ i, ‖rootsAt f i‖ ≤ 1) ∧
    (3 ≤ b → g.natDegree < S+1 →
      let δ : ℝ := ↑(S+1-g.natDegree : ℕ)
      rootTrace f ≤ (2 : ℝ)^b + δ + 4/3 * (4*δ + log ((2 : ℝ)^b)) + 1/3)

theorem main_bound {b q S : ℕ} (hb : 0 < b) (hs : S < (2^b)^2)
    (g : ℤ[X]) (hg : g.Monic) (hn : g.eval (-(2 : ℤ)^b) ≠ 0)
    (hd : ((2 : ℤ)^b * 2^q) ∣ g.eval (-(2 : ℤ)^b))
    (data : MainData b S g) : (q+b-1)/b ≤ S := by
  obtain ⟨l,z,f,hf,h0,h1,he,hdeg⟩ := factor_zero_one _ hg
  have hh : f.eval (-(2 : ℤ)^b) ≠ 0 := by
    intro h
    apply hn
    rw [he,eval_mul,eval_mul,h,mul_zero,mul_zero]
  obtain ⟨hcost,hzero,htrace⟩ := data.factor l z f hf h0 h1 he
  let δ := S+1-g.natDegree
  have hδ : δ + g.natDegree = S+1 := Nat.sub_add_cancel data.degree
  have hv : padicValInt 2 (f.eval (-(2 : ℤ)^b)) ≤ b*(f.natDegree+δ) := by
    apply factor_valuation_bound hb hs f hf h0 h1 hh hcost
    · intro hz
      have hu : ∏ i, ‖rootsAt f i‖ ≤ (1 : ℝ) := prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hzero (by omega) i)
      rw [← eval_zero_product f hf] at hu
      have he' : |f.eval 0| ≤ 1 := by exact_mod_cast hu
      have := abs_pos.mpr h0
      omega
    · exact fun hb3 hp => htrace hb3 (by omega)
  rw [← pow_add] at hd
  have hh' := val_of_dvd hn hd
  rw [he,factor_val b l z hb f hh] at hh'
  have hle : b*((q+b-1)/b) < b*(S+1) := by
    calc
      _ < b+q := ceil_lt b q hb
      _ ≤ b*l + b*(f.natDegree+δ) := hh'.trans (Nat.add_le_add_left hv _)
      _ = b*(l+(f.natDegree+δ)) := (Nat.mul_add _ _ _).symm
      _ ≤ b*(S+1) := Nat.mul_le_mul_left b (by omega)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hle)

/-- If the kernel-line denominator has too high a valuation to be
cleared after removing one X, the second invariant factor must carry
more than q bits. -/
theorem exceptional_dvd {b q : ℕ} {x y c : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ((2 : ℤ)^b * 2^q)*c ∣ x*y)
    (he : padicValInt 2 x < b + padicValInt 2 c) :
    q < padicValInt 2 y := by
  rw [← pow_add] at h
  have hv := val_of_dvd (mul_ne_zero hx hy)
    (show (2 : ℤ)^((b+q) + padicValInt 2 c) ∣ x*y by
      rw [pow_add]
      exact (mul_dvd_mul_left _ (padicValInt_dvd c)).trans h)
  rw [padicValInt.mul hx hy] at hv
  omega

/-- The only spectral inputs in the exceptional case are the rank bound,
the degree bound coming from two cyclic spaces, and the root energy. -/
structure ExceptionalData (b S : ℕ) (g h : ℤ[X]) : Prop where
  le_degree : h.natDegree ≤ g.natDegree
  rank : (g.natDegree : ℝ) + h.natDegree ≤ S + 2*log ((2 : ℝ)^b) + 2
  cost : ∀ (l : ℕ) (f : ℤ[X]), f.Monic → f.eval 0 ≠ 0 → h = X^l*f → rootCost f ≤ S

theorem exceptional_factor {b S : ℕ} (hb : 0 < b) (g h : ℤ[X])
    (hh : h.Monic) (hn : h.eval (-(2 : ℤ)^b) ≠ 0)
    (hs : S < (2^b)^2) (data : ExceptionalData b S g h) :
    (padicValInt 2 (h.eval (-(2 : ℤ)^b)) : ℝ)*log 2 ≤
      (h.natDegree : ℝ)*log ((2 : ℝ)^b) + S/(2 : ℝ)^b ∧
    (b = 1 → padicValInt 2 (h.eval (-(2 : ℤ)^b)) ≤ h.natDegree) := by
  obtain ⟨l,f,hf,h0,he,hd⟩ := strip_root h hh 0
  simp only [map_zero,sub_zero] at he
  have hcost := data.cost l f hf h0 he
  have hne : f.eval (-(2 : ℤ)^b) ≠ 0 := by
    intro hh'
    apply hn
    rw [he,eval_mul,hh',mul_zero]
  have hv : padicValInt 2 (h.eval (-(2 : ℤ)^b)) =
      b*l + padicValInt 2 (f.eval (-(2 : ℤ)^b)) := by
    rw [he,eval_mul,eval_pow,eval_X,
      padicValInt.mul (pow_ne_zero _ (neg_ne_zero.mpr (by positivity))) hne,neg_power_val]
  rw [hv,hd]
  constructor
  · obtain ⟨hz,hp⟩ := pos_products _ (fun _ => norm_nonneg _) h0 (eval_zero_product f hf)
    have hj := (product_count _ hz hp).trans hcost
    rw [factors_length] at hj
    have hh' := (val_le_log hne).trans (polynomial_log_bound _ hf (by positivity) hne hcost hj)
    push_cast at hh' ⊢
    rw [log_pow] at hh' ⊢
    linarith
  · intro hb1
    have h3 : S ≤ 3 := by subst b; norm_num at hs; omega
    have hunit := small_constant _ hf h0 (hcost.trans (by exact_mod_cast h3))
    have hz := eval_odd f (dvd_pow_self (2 : ℤ) hb.ne') hunit
    rw [padicValInt.eq_zero_of_not_dvd (p := 2) hz, hb1, one_mul]
    omega



/-- Cost of the exceptional branch, including the half grid. -/
theorem exceptional_cost {b q S : ℕ} (hb : 0 < b) (hs : S < (2^b)^2)
    (g h : ℤ[X]) (hh : h.Monic) (hn : h.eval (-(2 : ℤ)^b) ≠ 0)
    (hv : q < padicValInt 2 (h.eval (-(2 : ℤ)^b)))
    (data : ExceptionalData b S g h) :
    2*((q+b-1)/b) < (2^b)^2 + S := by
  obtain ⟨hval,hsmall⟩ := exceptional_factor hb g h hh hn hs data
  have hr := data.rank
  have hle : (h.natDegree : ℝ) ≤ g.natDegree := by exact_mod_cast data.le_degree
  by_cases hb1 : b = 1
  · have hh' := hv.trans_le (hsmall hb1)
    have hq : (q : ℝ)+1 ≤ h.natDegree := by exact_mod_cast hh'
    subst b
    norm_num at hr ⊢
    have hq' : 2 * (q : ℝ) < 4 + S := by linarith [log_two_lt_d9]
    exact_mod_cast hq'
  have hb2 : 2 ≤ b := by omega
  have hd : (4 : ℝ) ≤ 2^b := by
    exact (show (4 : ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hb2)
  have ht := ceil_lt b q hb
  have htt : (b : ℝ) * ↑((q+b-1)/b : ℕ) < b + (q : ℝ) := by exact_mod_cast ht
  have hvv : (q : ℝ) < padicValInt 2 (h.eval (-(2 : ℤ)^b)) := by exact_mod_cast hv
  have hl : log 2 > 0 := log_pos (by norm_num)
  have ht' := mul_lt_mul_of_pos_right htt hl
  have hv' := mul_lt_mul_of_pos_right hvv hl
  have hfinal : 2 * (↑((q+b-1)/b : ℕ) : ℝ) < (S : ℝ) + ((2 : ℝ)^b)^2 := by
    apply exceptional_bound (r := S + 2*log ((2 : ℝ)^b)) (j := h.natDegree)
      (a := ((b : ℝ) + q) * log 2) hd (by exact_mod_cast hs) le_rfl (by linarith)
    · rw [log_pow]; linarith
    · rw [add_mul, ← log_pow]
      exact add_lt_add_right (hv'.trans_le hval) _
  rw [add_comm (S : ℝ)] at hfinal
  exact_mod_cast hfinal

/-- Arithmetic endpoint for the singular case. The two polynomial
divisibilities are independent of the spectral comparison hypotheses. -/
theorem second_of_spectral_data {b q S : ℕ} (hb : 0 < b) (hs : S < (2^b)^2)
    (g h : ℤ[X]) (c : ℤ) (hg : g.Monic) (hh : h.Monic)
    (hgn : g.eval (-(2 : ℤ)^b) ≠ 0) (hhn : h.eval (-(2 : ℤ)^b) ≠ 0)
    (h₁ : (2 : ℤ)^b * 2^q ∣ g.eval (-(2 : ℤ)^b))
    (h₂ : ((2 : ℤ)^b * 2^q)*c ∣ g.eval (-(2 : ℤ)^b)*h.eval (-(2 : ℤ)^b))
    (hm : g.eval 0 ≠ 0 ∨ b + padicValInt 2 c ≤ padicValInt 2 (g.eval (-(2 : ℤ)^b)) →
      MainData b S g)
    (he : g.eval 0 = 0 → padicValInt 2 (g.eval (-(2 : ℤ)^b)) < b + padicValInt 2 c →
      ExceptionalData b S g h) :
    2*min ((q+b-1)/b) ((2^b)^2) < (2^b)^2 + S := by
  by_cases h' : g.eval 0 ≠ 0 ∨ b + padicValInt 2 c ≤ padicValInt 2 (g.eval (-(2 : ℤ)^b))
  · have := main_bound hb hs g hg hgn h₁ (hm h')
    omega
  · push Not at h'
    have hv := exceptional_dvd hgn hhn h₂ h'.2
    have := exceptional_cost hb hs g h hh hhn hv (he h'.1 h'.2)
    omega

end ATG.Second
