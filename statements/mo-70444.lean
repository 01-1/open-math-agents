import Mathlib
/-! # Interpreting a non-integer shape parameter for the gamma distribution
https://mathoverflow.net/questions/70444

We specify the exponential and gamma laws by their Laplace transforms (at all positive arguments). A finite independent sum, even with unequal rates, forces the gamma shape to be the number of summands. -/
namespace OMA.S_mo_70444
open ProbabilityTheory MeasureTheory
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (_ : 0 < n) (X : Fin n → Ω → ℝ) (_ : ∀ i, Measurable (X i))
    (_ : iIndepFun X μ) (r : Fin n → ℝ) (_ : ∀ i, 0 < r i)
    {a b : ℝ} (_ : 0 < a) (_ : 0 < b),
    (∀ i t, 0 < t → mgf (X i) μ (-t) = r i / (r i + t)) →
    (∀ t, 0 < t → mgf (∑ i, X i) μ (-t) = (b / (b+t)) ^ a) → a = n := by sorry
end OMA.S_mo_70444
