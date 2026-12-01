import Mathlib
/-! # Does every non-locally compact metric space admit a violation of Lebesgue's theorem?
https://mathoverflow.net/questions/297917

We use the usual locally finite Borel measures and centered open balls. -/
namespace OMA.S_mo_297917
open MeasureTheory Metric Filter Topology
theorem main : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X], ¬ LocallyCompactSpace X → ∃ (μ : Measure X), IsLocallyFiniteMeasure μ ∧ ∃ s : Set X, MeasurableSet s ∧ ¬ (∀ᵐ x ∂μ, x ∈ s → Tendsto (fun r : ℝ => μ (s ∩ ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 1)) := by sorry
end OMA.S_mo_297917
