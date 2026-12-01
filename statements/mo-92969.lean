import Mathlib

/-! # Harmonic function and MVP
Source: https://mathoverflow.net/questions/92969

Already on the real line, there is a smooth nonharmonic function with the
spherical mean value property at every positive integral multiple of a fixed
radius. A sphere in the line has two endpoints of equal weight and the
Laplacian in this dimension is the second derivative. -/
namespace OMA.S_mo_92969

theorem main : ∃ (f : ℝ → ℝ) (r : ℝ), ContDiff ℝ (⊤ : ℕ∞) f ∧ 0 < r ∧
    (∀ (k : ℕ), 0 < k → ∀ x : ℝ,
      (f (x + k*r) + f (x - k*r)) / 2 = f x) ∧
    ¬ (∀ x : ℝ, deriv (deriv f) x = 0) := by sorry

end OMA.S_mo_92969
