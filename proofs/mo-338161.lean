import OMAStatements.S_mo_338161

open OMA.S_mo_338161
open scoped Matrix.Norms.Frobenius

section

variable {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c]

private theorem support_subset_iff {X : Matrix c r 𝕜} {S : Finset (c × r)} :
    matrixSupport X ⊆ S ↔ X ∈ supportedMatrices S := by
  classical
  change matrixSupport X ⊆ S ↔ ∀ ij ∉ S, X ij.1 ij.2 = 0
  constructor
  · intro h ij hij
    by_contra hne
    exact hij (h (by simpa [matrixSupport] using hne))
  · intro h ij hij
    by_contra hn
    have hne : X ij.1 ij.2 ≠ 0 := by simpa [matrixSupport] using hij
    exact hne (h ij hn)

private theorem norm_matrixToEuclidean (A : Matrix c c 𝕜) :
    ‖matrixToEuclidean A‖ = ‖A‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Fintype.sum_prod_type, Real.rpow_two]
  rfl

private theorem mem_allowedPatterns {budget : ℕ} {S : Finset (c × r)} :
    S ∈ allowedPatterns budget ↔ S.card ≤ budget := by
  simp [allowedPatterns]

variable [DecidableEq c]

private theorem productError_eq (M : Matrix r c 𝕜) (X : Matrix c r 𝕜) :
    ‖matrixToEuclidean (X * M) - matrixToEuclidean (1 : Matrix c c 𝕜)‖ = ‖X * M - 1‖ := by
  rw [← map_sub, norm_matrixToEuclidean]

private theorem patternError_le (M : Matrix r c 𝕜) {S : Finset (c × r)}
    {X : Matrix c r 𝕜} (hX : X ∈ supportedMatrices S) :
    patternError M S ≤ ‖X * M - 1‖ := by
  let target := matrixToEuclidean (1 : Matrix c c 𝕜)
  let U := attainableProducts M S
  have hProduct : matrixToEuclidean (X * M) ∈ U := ⟨X, hX, rfl⟩
  let error (y : U) : ℝ := ‖target - (y : EuclideanSpace 𝕜 (c × c))‖
  have hBdd : BddBelow (Set.range error) := by
    use 0
    rintro _ ⟨y, rfl⟩
    exact norm_nonneg _
  calc
    patternError M S = ⨅ y, error y := Submodule.starProjection_minimal (U := U) target
    _ ≤ error ⟨_, hProduct⟩ := ciInf_le hBdd _
    _ = ‖X * M - 1‖ := (norm_sub_rev _ _).trans (productError_eq M X)

private theorem patternError_attained (M : Matrix r c 𝕜) (S : Finset (c × r)) :
    ∃ X : Matrix c r 𝕜, X ∈ supportedMatrices S ∧ ‖X * M - 1‖ = patternError M S := by
  let target := matrixToEuclidean (1 : Matrix c c 𝕜)
  let U := attainableProducts M S
  have hProjection := U.starProjection_apply_mem target
  change ∃ X : Matrix c r 𝕜, X ∈ supportedMatrices S ∧
    matrixToEuclidean (X * M) = U.starProjection target at hProjection
  obtain ⟨X, hX, hProduct⟩ := hProjection
  refine ⟨X, hX, ?_⟩
  calc
    ‖X * M - 1‖ = ‖matrixToEuclidean (X * M) - target‖ := (productError_eq M X).symm
    _ = patternError M S := by rw [hProduct, norm_sub_rev]; rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M _ budget _ ε
  have lowerBound (X : Matrix c r 𝕜) (hX : (matrixSupport X).card ≤ budget) :
      bestError M budget ≤ ‖X * M - 1‖ := by
    have hAllowed := mem_allowedPatterns.mpr hX
    have hSupported : X ∈ supportedMatrices (matrixSupport X) :=
      support_subset_iff.mp (fun _ h => h)
    exact (Finset.inf'_le (patternError M) hAllowed).trans (patternError_le M hSupported)
  have hMinimum : ∃ S ∈ allowedPatterns budget, bestError M budget = patternError M S := by
    unfold bestError
    exact Finset.exists_mem_eq_inf' _ _
  obtain ⟨S, hS, hMin⟩ := hMinimum
  obtain ⟨X, hSupported, hError⟩ := patternError_attained M S
  have hBudget : (matrixSupport X).card ≤ budget :=
    (Finset.card_le_card (support_subset_iff.mpr hSupported)).trans (mem_allowedPatterns.mp hS)
  rw [← hError] at hMin
  exact ⟨⟨fun ⟨Y, hY, h⟩ => (lowerBound Y hY).trans h,
           fun h => ⟨X, hBudget, hMin ▸ h⟩⟩,
         ⟨fun ⟨Y, hY, h⟩ => lt_of_le_of_lt (lowerBound Y hY) h,
           fun h => ⟨X, hBudget, hMin ▸ h⟩⟩⟩
