import Mathlib

/-! # Simplify Kantorovich–Rubinstein duality when distributions share a common marginal
Source: https://mathoverflow.net/questions/386874
-/
namespace OMA.S_mo_386874
open MeasureTheory

/-- Values of the expectation difference on integrable test functions. -/
def values {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) (C : (Z → ℝ) → Prop) : Set ℝ :=
  {r | ∃ f, C f ∧ Integrable f μ ∧ Integrable f ν ∧ r = (∫ z, f z ∂μ) - ∫ z, f z ∂ν}

/-- Proposed replacement of the joint Lipschitz class in the KR formula
(standard max metric on the product; both laws have finite first moment). -/
theorem main : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  (μ ν : Measure (X × Y)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
  (∃ p, Integrable (fun z => dist z p) μ ∧ Integrable (fun z => dist z p) ν) →
  μ.map Prod.fst = ν.map Prod.fst →
  sSup (values μ ν (LipschitzWith 1)) = sSup (values μ ν (fun f => (∀ y, Continuous (fun x => f (x,y))) ∧ ∀ x, LipschitzWith 1 (fun y => f (x,y)))) := by sorry
end OMA.S_mo_386874
