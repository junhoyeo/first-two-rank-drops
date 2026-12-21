module

public import ATG.Six
public import ATG.TwoLevels

@[expose] public section

namespace ATG

/-- The non-sharp instance of the rounded determinant bound in the paper.
The proof does not use a finite search. -/
theorem six_exact :
    IsLeast { e : ℝ | ∃ Z : Matrix (Fin 6) (Fin 6) ℝ, ∃ K : Matrix (Fin 6) (Fin 6) ℤ,
      Grid 4 Z ∧ Z.rank ≤ 4 ∧ error 8 Z K = e } ((1 : ℝ) / 2) := by
  refine ⟨six_upper, ?_⟩
  rintro e ⟨Z, K, hg, hr, rfl⟩
  exact six_lower Z K hg hr

end ATG
