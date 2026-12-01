import Mathlib
/-! # Boundedness of integral operators on spaces of continuous functions
https://mathoverflow.net/questions/347120

A sufficient condition for all three spaces: an integrable dominating envelope,
a.e. continuity in the output variable, and common compact output support. -/
namespace OMA.S_mo_347120
open MeasureTheory
open scoped BoundedContinuousFunction
theorem main : ∀ {K : Type*} [MetricSpace K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) (k : K → K → ℝ) (g : K → ℝ) (S : Set K), IsCompact S →
    Integrable g μ → (∀ x, AEStronglyMeasurable (k x) μ) →
    (∀ x, ∀ᵐ y ∂μ, ‖k x y‖ ≤ g y) → (∀ᵐ y ∂μ, Continuous (fun x => k x y)) →
    (∀ x ∉ S, ∀ᵐ y ∂μ, k x y = 0) → ∀ (f : K →ᵇ ℝ),
    let T := fun x => ∫ y, k x y * f y ∂μ
    Continuous T ∧ UniformContinuous T ∧ Filter.Tendsto T (Filter.cocompact K) (nhds 0) ∧
      ∀ x, ‖T x‖ ≤ (∫ y, g y ∂μ) * ‖f‖ := by sorry
end OMA.S_mo_347120