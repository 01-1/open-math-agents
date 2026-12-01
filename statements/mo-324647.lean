import Mathlib
/-! # Perturbation theory compact operator
https://mathoverflow.net/questions/324647

The spectral mass of a unit approximate eigenvector on any orthonormal family of distant eigenvectors is at most (ε/r)² (expressed by finite partial sums).
-/
namespace OMA.S_mo_324647
open scoped InnerProductSpace
universe u
theorem main : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H), IsCompactOperator K → IsSelfAdjoint K → ∀ (x : H) (l : ℂ) (ε r : ℝ), ‖x‖ = 1 → ‖K x - l • x‖ ≤ ε → 0 < r → ∀ {ι : Type u} (v : ι → H) (a : ι → ℂ) (s : Finset ι), Orthonormal ℂ v → (∀ i ∈ s, K (v i) = a i • v i) → (∀ i ∈ s, r ≤ ‖a i - l‖) → r^2 * (∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖^2) ≤ ε^2 := by sorry
end OMA.S_mo_324647
