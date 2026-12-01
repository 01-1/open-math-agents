import Mathlib
/-! # Least square given constraint on subcomponents
https://mathoverflow.net/questions/47025

Eliminate the free block by orthogonal projection; finite meshes on the remaining sphere give numerical solutions with certified additive error.
-/
namespace OMA.S_mo_47025
theorem main : ∀ {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (A : E →L[ℝ] H) (B : F →L[ℝ] H) (b : H) (g : ℝ), 0 ≤ g →
 let S := LinearMap.range A.toLinearMap
 let p := fun y : F => S.starProjection (b - B y)
 let r := fun y : F => ‖b - B y - p y‖
 let mesh := fun (δ : ℝ) (T : Finset F) => (∀ y ∈ T, ‖y‖ = g) ∧ (∀ v : F, ‖v‖ = g → ∃ y ∈ T, ‖y-v‖ ≤ δ)
 (∃ x y, ‖y‖ = g ∧ A x = p y ∧ ∀ u v, ‖v‖ = g → ‖A x + B y - b‖ ≤ ‖A u + B v - b‖) ∧
 ∀ δ : ℝ, 0 < δ → (∃ T, mesh δ T) ∧ ∀ T, mesh δ T → ∃ y ∈ T, ∃ x, A x = p y ∧ (∀ z ∈ T, r y ≤ r z) ∧ ∀ u v, ‖v‖ = g → ‖A x + B y - b‖ ≤ ‖A u + B v - b‖ + ‖B‖ * δ := by sorry
end OMA.S_mo_47025
