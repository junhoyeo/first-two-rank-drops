module

public import ATG.SecondMinpoly.Transfer
public import ATG.SecondBlock
public import ATG.SecondCompat.Basic

@[expose] public section

/-!
The orthogonal compression over the reals has the same minimal polynomial
as the rational restriction after coefficient extension. The rational
hyperplane is generally not the orthogonal complement of the right kernel
line, so we explicitly use the oblique inverse to orthogonal projection.
-/

noncomputable section

namespace ATG.Second

open Polynomial Module Matrix Block Compat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Minpoly

def embed (x : ι → ℚ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (x i:ℝ))

omit [Fintype ι] [DecidableEq ι] in
theorem embed_add (x y : ι → ℚ) : embed (x+y) = embed x + embed y := by
  ext i
  simp [embed]

omit [Fintype ι] [DecidableEq ι] in
theorem embed_smul (a : ℚ) (x : ι → ℚ) : embed (a • x) = (a:ℝ) • embed x := by
  ext i
  simp [embed]

omit [Fintype ι] [DecidableEq ι] in
theorem embed_int (u : ι → ℤ) : embed (fun i => (u i:ℚ)) = vector u := by
  ext i
  simp [embed, vector]

theorem embed_apply (A : Matrix ι ι ℤ) (x : ι → ℚ) :
    embed ((A.map (algebraMap ℤ ℚ)).mulVecLin x) = operator A (embed x) := by
  ext i
  change ((∑ j, (algebraMap ℤ ℚ (A i j))*x j : ℚ) : ℝ) =
    ∑ j, (A i j:ℝ)*(x j:ℝ)
  simp

def J (u v : ι → ℤ) (x : W v) : H (unit u) := projection (unit u) (embed x.val)

omit [DecidableEq ι] in
theorem proj_vector (u : ι → ℤ) (hu : u ≠ 0) : projection (unit u) (vector u) = 0 := by
  have he : vector u = ‖vector u‖ • unit u :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr (vector_ne hu)) (vector u)).symm
  conv_lhs => rhs; rw [he]
  rw [map_smul, projection_self, smul_zero]

theorem span (u v : ι → ℤ) (hc : v ⬝ᵥ u ≠ 0)
    (f : Module.End ℝ (H (unit u))) (hf : ∀ x, f (J u v x) = 0) : f = 0 := by
  have hu : u ≠ 0 := by intro h; simp [h] at hc
  let Q := dotProductBilin ℚ ℚ (fun i => (v i:ℚ))
  let U := fun i => (u i:ℚ)
  have hq : Q U ≠ 0 := fun h => hc ((mem_W v u).mp h)
  have hforce (x : ι → ℚ) : f (projection (unit u) (embed x)) = 0 := by
    let c := -(Q x / Q U)
    have hmem : x + c • U ∈ W v := by
      change Q (x+c • U) = 0
      rw [map_add, map_smul, smul_eq_mul]
      unfold c
      rw [neg_mul, div_mul_cancel₀ _ hq, add_neg_cancel]
    have ht := hf ⟨_,hmem⟩
    change f (projection (unit u) (embed (x + c • U))) = 0 at ht
    rw [embed_add, embed_smul, show embed U = vector u from embed_int u,
      map_add, map_smul, proj_vector u hu, smul_zero, add_zero] at ht
    exact ht
  have hmap : f ∘ₗ projection (unit u) = 0 := by
    apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
    intro i
    have he : embed (Pi.single i (1:ℚ)) = EuclideanSpace.single i (1:ℝ) := by
      ext j
      by_cases h : j = i <;> simp [embed, Pi.single_apply, h]
    simpa only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, LinearMap.zero_apply, he] using
      hforce (Pi.single i (1:ℚ))
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hmap (x : EuclideanSpace ℝ ι)
  rw [LinearMap.comp_apply, projection_coe, LinearMap.zero_apply] at hx
  exact hx

omit [DecidableEq ι] in
theorem tests (u v : ι → ℤ) (hc : v ⬝ᵥ u ≠ 0) (x : W v) (hx : x ≠ 0) :
    ∃ (f : H (unit u) →ₗ[ℝ] ℝ) (g : W v →ₗ[ℚ] ℚ),
      (∀ y, f (J u v y) = g y) ∧ g x ≠ 0 := by
  have hu : u ≠ 0 := by intro h; simp [h] at hc
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
  let g : W v →ₗ[ℚ] ℚ := (LinearMap.proj i).comp (W v).subtype
  let Q := (dotProductBilin ℝ ℝ (fun i => (v i:ℝ))).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  let ev : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : ι => ℝ) i
  have hQ : Q (vector u) ≠ 0 := by
    change (fun i => (v i:ℝ)) ⬝ᵥ (fun i => (u i:ℝ)) ≠ 0
    have ht := (Int.castRingHom ℝ).map_dotProduct v u
    exact ht ▸ (Int.cast_ne_zero.mpr hc : ((v ⬝ᵥ u:ℤ):ℝ) ≠ 0)
  let F := ev - (ev (vector u) / Q (vector u)) • Q
  have hz : F (unit u) = 0 := by
    have he : F (vector u) = 0 := by
      simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hQ, sub_self]
    rw [unit, map_smul, he, smul_zero]
  refine ⟨F.comp (H (unit u)).subtype,g,?_,hi⟩
  intro y
  have hm : Q (embed y.val) = 0 := by
    have ht : (fun i => (v i:ℚ)) ⬝ᵥ y.val = 0 := y.property
    change (fun i => (v i:ℝ)) ⬝ᵥ (fun i => (y.val i:ℝ)) = 0
    simp only [dotProduct] at ht ⊢
    exact_mod_cast ht
  change F (projection (unit u) (embed y.val)) = (y.val i:ℝ)
  rw [projection_eq (norm_unit hu), map_sub, map_smul, hz, smul_zero, sub_zero]
  simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, hm, smul_zero, sub_zero]
  rfl

end Minpoly

/-- Coefficient extension from the invariant rational hyperplane to the real
orthogonal compression along the right eigenline. -/
theorem minpoly_compression (d : ℤ) (A : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hc : v ⬝ᵥ u ≠ 0) (hr : (d • (1:Matrix ι ι ℤ) + A) *ᵥ u = 0)
    {hP : W v ≤ (W v).comap (A.map (algebraMap ℤ ℚ)).mulVecLin}
    (g : ℤ[X]) (hg : g.map (algebraMap ℤ ℚ) =
      minpoly ℚ ((A.map (algebraMap ℤ ℚ)).mulVecLin.restrict (p:=W v) (q:=W v) (fun _ hx => hP hx))) :
    g.map (Int.castRingHom ℝ) = minpoly ℝ (R (operator A) (unit u)) := by
  have hu : u ≠ 0 := by intro h; simp [h] at hc
  have hmap : g.map (Int.castRingHom ℝ) =
      (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [hmap,hg]
  apply Minpoly.transfer _ _ (Minpoly.J u v) _ _ _ (Minpoly.span u v hc)
    (Minpoly.tests u v hc)
  · intro x
    change projection (unit u) (Minpoly.embed ((A.map (algebraMap ℤ ℚ)).mulVecLin x.val)) = _
    rw [Minpoly.embed_apply, proj_intertwine _ (norm_unit hu) (unit_eigen d A u hr)]
    rfl
  · intro x y
    simp only [Minpoly.J, Submodule.coe_add, Minpoly.embed_add, map_add]
  · intro a x
    simp only [Minpoly.J, Submodule.coe_smul_of_tower, Minpoly.embed_smul, map_smul]

end ATG.Second
