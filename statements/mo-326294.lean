import Mathlib
/-! # Approximation of functions in Lᵖ(ℝᵈ; L∞)
https://mathoverflow.net/questions/326294
-/
namespace OMA.S_mo_326294
open MeasureTheory Filter
open scoped ENNReal Topology
abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev Y (d : ℕ) (R : ℝ) := Lp ℝ ∞ ((volume : Measure (X d)).restrict (Metric.closedBall 0 R))
/-- Compactly supported smooth approximants are in particular bounded C² maps. The inner supremum is the essential supremum, i.e. the norm of `Y`. -/
theorem main : ∀ (d : ℕ), 0 < d → ∀ R : ℝ, 0 < R → ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∀ f : X d → Y d R, MemLp f p volume → ∃ g : ℕ → X d → Y d R, (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (g n) ∧ HasCompactSupport (g n)) ∧ Tendsto (fun n => eLpNorm (g n - f) p volume) atTop (𝓝 0) := by sorry
end OMA.S_mo_326294
