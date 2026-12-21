module

public import ATG.Second.Valuation
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-!
# Clearing the kernel projection over the integral lattice
-/

namespace ATG.Second

open Matrix Polynomial

theorem cancel_twos {x c : ℤ} (b : ℕ) (hx : x ≠ 0)
    (h : c ∣ (2 : ℤ)^b*x) (hv : padicValInt 2 c ≤ padicValInt 2 x) :
    c ∣ x := by
  obtain ⟨r,hr⟩ := h
  have hn : c*r ≠ 0 := by rw [← hr]; exact mul_ne_zero (by positivity) hx
  have h1 := left_ne_zero_of_mul hn
  have h2 := right_ne_zero_of_mul hn
  have hv' := congrArg (padicValInt 2) hr
  rw [padicValInt.mul (by positivity) hx, power_val, padicValInt.mul h1 h2] at hv'
  have hd : (2 : ℤ)^b ∣ r :=
    (padicValInt_dvd_iff (p := 2) b r).mpr (Or.inr (by omega))
  obtain ⟨k,rfl⟩ := hd
  refine ⟨k,?_⟩
  rw [mul_left_comm c] at hr
  exact mul_left_cancel₀ (by positivity : (2 : ℤ)^b ≠ 0) hr

variable {ι : Type*} [Fintype ι]

/-- If g annihilates the complementary hyperplane, then its value on
the eigenline is divisible by the integral pairing of the two generators. -/
theorem pairing_dvd {u v : ι → ℤ} (T : Module.End ℤ (ι → ℤ))
    (hu : ∃ a, u ⬝ᵥ a = 1) (hv : ∃ a, v ⬝ᵥ a = 1)
    {d : ℤ} (he : T u = (-d) • u)
    (g : ℤ[X]) (hg : ∀ x, v ⬝ᵥ x = 0 → aeval T g x = 0) :
    v ⬝ᵥ u ∣ g.eval (-d) := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hu
  have h := hg ((v ⬝ᵥ u) • x - u) (by
    rw [dotProduct_sub,dotProduct_smul,hx,smul_eq_mul,mul_one,sub_self])
  rw [map_sub, map_zsmul, Module.End.aeval_apply_of_mem_apply_eq_smul he,
    sub_eq_zero] at h
  have hh := congrArg (fun z => z ⬝ᵥ y) h
  simp only [smul_dotProduct,smul_eq_mul,hy,mul_one] at hh
  exact ⟨_,hh.symm⟩

/-- In the main case with g=Xp, one can replace g by p in the divisibility. -/
theorem pairing_dvd_divX {u v : ι → ℤ} (T : Module.End ℤ (ι → ℤ))
    (hu : ∃ a, u ⬝ᵥ a = 1) (hv : ∃ a, v ⬝ᵥ a = 1)
    {b : ℕ} (he : T u = (-(2 : ℤ)^b) • u)
    (p : ℤ[X]) (hn : (X*p).eval (-(2 : ℤ)^b) ≠ 0)
    (hg : ∀ x, v ⬝ᵥ x = 0 → aeval T (X*p) x = 0)
    (hval : b + padicValInt 2 (v ⬝ᵥ u) ≤ padicValInt 2 ((X*p).eval (-(2 : ℤ)^b))) :
    v ⬝ᵥ u ∣ p.eval (-(2 : ℤ)^b) := by
  have h := pairing_dvd T hu hv he (X*p) hg
  rw [eval_mul,eval_X,neg_mul] at h hn hval
  have hh := right_ne_zero_of_mul (neg_ne_zero.mp hn)
  rw [show ∀ x : ℤ, padicValInt 2 (-x) = padicValInt 2 x from
    fun x => by simp only [padicValInt, Int.natAbs_neg],
    padicValInt.mul (by positivity) hh,power_val] at hval
  exact cancel_twos b hh (dvd_neg.mp h) (by omega)

/-- For every integral test vector the corrected output lies in the
kernel of T and agrees with p(T) modulo the integral eigenline. -/
theorem integral_projection {u v : ι → ℤ} (T : Module.End ℤ (ι → ℤ))
    {d : ℤ} (he : T u = (-d) • u) (hc : v ⬝ᵥ u ≠ 0)
    (p : ℤ[X]) (hg : ∀ x, v ⬝ᵥ x = 0 → aeval T (X*p) x = 0)
    (hdiv : v ⬝ᵥ u ∣ p.eval (-d)) (x : ι → ℤ) :
    ∃ y : ι → ℤ, T y = 0 ∧ ∃ a : ℤ, y = aeval T p x - a • u := by
  obtain ⟨k,hk⟩ := hdiv
  let a := (v ⬝ᵥ x) * k
  refine ⟨aeval T p x - a • u,?_,a,rfl⟩
  have h := hg ((v ⬝ᵥ u) • x - (v ⬝ᵥ x) • u) (by
    rw [dotProduct_sub, dotProduct_smul,dotProduct_smul, smul_eq_mul,smul_eq_mul,mul_comm,
      sub_self])
  rw [map_sub,map_zsmul,map_zsmul,Module.End.aeval_apply_of_mem_apply_eq_smul he,
    eval_mul,eval_X,hk,map_mul,aeval_X,Module.End.mul_apply] at h
  rw [map_sub,map_zsmul,he]
  funext i
  have hh := congrFun h i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh ⊢
  apply mul_left_cancel₀ hc
  dsimp only [a]
  linear_combination hh

end ATG.Second
