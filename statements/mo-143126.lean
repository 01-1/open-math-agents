import Mathlib
/-! # Complex contour integral calculation after Möbius transformation
https://mathoverflow.net/questions/143126

The original improper integral diverges at its lower endpoint, even with a fixed positive upper cutoff. -/
namespace OMA.S_mo_143126
open Filter MeasureTheory
 theorem main : ∀ (α β σ L R : ℝ), 0 < σ → 0 < R →
 Tendsto (fun t : ℝ => ∫ x in t..R, (Complex.exp (((α : ℂ) - Complex.I * x * β) / ((1 + x^2 * σ^2 : ℝ) : ℂ)) / (((1 + x^2 * σ^2)^L * x : ℝ) : ℂ)).re) (nhdsWithin 0 (Set.Ioi 0)) atTop := by sorry
end OMA.S_mo_143126
