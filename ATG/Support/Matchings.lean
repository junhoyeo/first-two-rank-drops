module

public import ATG.Support.Basic

@[expose] public section

/-!
Matchings of a square submatrix with fixed row and column sets have
the same boundary over 𝔽₂. Thus the difference of two matchings belongs
to the incidence kernel, even if the row and column sets differ.
-/

open Matrix Finset Equiv

namespace ATG.Support
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def hit (A : Matrix ι ι ℤ) (u v : ι) : Edge A → ZMod 2 :=
  if h : u ≠ v ∧ A u v ≠ 0 then Pi.single (⟨(u,v),h⟩ : Edge A) 1 else 0

def code (A : Matrix ι ι ℤ) (r c : κ ↪ ι) (σ : Perm κ) : Edge A → ZMod 2 :=
  ∑ i, hit A (r (σ i)) (c i)

def valid (A : Matrix ι ι ℤ) (r c : κ ↪ ι) (σ : Perm κ) : Prop :=
  ∀ i, r (σ i) = c i ∨ A (r (σ i)) (c i) ≠ 0

omit [Fintype ι] in
lemma hit_apply (A : Matrix ι ι ℤ) (u v : ι) (e : Edge A) :
    hit A u v e = if u = e.val.1 ∧ v = e.val.2 then 1 else 0 := by
  rcases e with ⟨⟨x,y⟩,he⟩
  by_cases h : u = x ∧ v = y
  · rcases h with ⟨rfl,rfl⟩
    simp [hit, he]
  · simp only [hit]
    split
    · simp [h]
    · simp

omit [Fintype ι] [DecidableEq κ] in
lemma code_apply (A : Matrix ι ι ℤ) (r c : κ ↪ ι) (σ : Perm κ)
    (i : κ) {u : ι} (hu : u ≠ c i ∧ A u (c i) ≠ 0) :
    code A r c σ ⟨(u,c i),hu⟩ = if r (σ i) = u then 1 else 0 := by
  classical
  simp only [code, Finset.sum_apply, hit_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype ι] [DecidableEq κ] in
lemma code_inj {A : Matrix ι ι ℤ} {r c : κ ↪ ι} {σ τ : Perm κ}
    (hs : valid A r c σ) (ht : valid A r c τ)
    (he : code A r c σ = code A r c τ) : σ = τ := by
  ext i
  by_contra hn
  have hne := r.injective.ne hn
  by_cases hu : r (σ i) = c i
  · have hv : r (τ i) ≠ c i := by rw [← hu]; exact hne.symm
    have he' := congrFun he (⟨(r (τ i),c i),hv,(ht i).resolve_left hv⟩ : Edge A)
    simp [code_apply, hne] at he'
  · have he' := congrFun he (⟨(r (σ i),c i),hu,(hs i).resolve_left hu⟩ : Edge A)
    simp [code_apply, hne.symm] at he'

lemma hit_boundary (A : Matrix ι ι ℤ) (u v : ι) (h : u = v ∨ A u v ≠ 0) :
    (incidence A).mulVecLin (hit A u v) = Pi.single u 1 - Pi.single v 1 := by
  by_cases hv : u = v
  · subst v
    simp [hit]
  · have hne : u ≠ v ∧ A u v ≠ 0 := ⟨hv,h.resolve_left hv⟩
    ext i
    simp [hit, hne, Matrix.mulVec, dotProduct, incidence, Pi.single_apply, mul_ite]

omit [DecidableEq κ] in
lemma code_boundary {A : Matrix ι ι ℤ} {r c : κ ↪ ι} {σ : Perm κ}
    (hs : valid A r c σ) :
    (incidence A).mulVecLin (code A r c σ) =
      (∑ i, Pi.single (r i) 1) - ∑ i, Pi.single (c i) 1 := by
  unfold code
  rw [map_sum]
  simp_rw [fun i => hit_boundary A (r (σ i)) (c i) (hs i)]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => (Pi.single (r i) 1 : ι → ZMod 2))]

omit [DecidableEq κ] in
theorem card_matchings {A : Matrix ι ι ℤ} {r c : κ ↪ ι}
    (S : Finset (Perm κ)) (hs : ∀ σ ∈ S, valid A r c σ) :
    S.card ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (incidence A).mulVecLin) := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨τ,ht⟩ := h
    let K := LinearMap.ker (incidence A).mulVecLin
    let f : S → K := fun σ =>
      ⟨code A r c σ.val - code A r c τ, by
        rw [LinearMap.mem_ker, map_sub, code_boundary (hs σ.val σ.property),
          code_boundary (hs τ ht), sub_self]⟩
    have hi : Function.Injective f := by
      intro σ π he
      have hz := congrArg Subtype.val he
      apply Subtype.ext
      exact code_inj (hs _ σ.property) (hs _ π.property) (sub_left_inj.mp hz)
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card] at hc
    exact hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end ATG.Support
