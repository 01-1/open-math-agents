import Mathlib
/-! # Bounded form in complex complete manifold
Source: https://mathoverflow.net/questions/363035

Necessary degree-zero case on the complete Euclidean complex line. For a smooth real zero-form its exterior derivative is its real Fréchet derivative, with the cotangent operator norm.
-/
namespace OMA.S_mo_363035

theorem main : ∀ f : ℂ → ℝ, ContDiff ℝ ⊤ f → (∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) → ∃ D : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ D := by sorry

end OMA.S_mo_363035
