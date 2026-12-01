import Mathlib
/-! # Mixed partial derivatives of planar functions converging to delta distribution
https://mathoverflow.net/questions/371920 -/
namespace OMA.S_mo_371920
open MeasureTheory Filter Topology
open scoped ContDiff
theorem main : ∀ f : ℕ → ℝ × ℝ → ℝ, (∀ k, ContDiff ℝ 2 (f k)) → (∀ k p, 0 < f k p) → (∀ k x, Integrable (fun y => f k (x,y)) ∧ (∫ y, f k (x,y)) = 1) → (∀ x (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → Tendsto (fun k => ∫ y, f k (x,y) * φ y) atTop (𝓝 (φ x))) → ∃ᶠ k in atTop, ∀ᵐ x : ℝ, deriv (fun y => deriv (fun z => Real.log (f k (z,y))) x) x ≠ 0 := by sorry
end OMA.S_mo_371920
