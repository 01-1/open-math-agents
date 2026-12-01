import Mathlib
/-! # Optimality condition for non-differentiable constrained convex optimization problem
https://mathoverflow.net/questions/167745

Subgradients are expressed as covectors, with their global supporting inequality.
-/
namespace OMA.S_mo_167745
theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (D : Set E) (x : E), ConvexOn ℝ Set.univ f → Convex ℝ D → x ∈ D → ((∀ y ∈ D, f x ≤ f y) ↔ ∃ v : E →L[ℝ] ℝ, (∀ z, f x + v (z-x) ≤ f z) ∧ ∀ y ∈ D, 0 ≤ v (y-x)) := by sorry
end OMA.S_mo_167745
