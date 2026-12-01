import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_485791

/-- Expected minimum cardinality of a finite subcover of the unit circle by
the open balls of radius 1/j, j ≥ m, with independent uniform centers. -/
noncomputable def expectedSize (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ (x : ℕ → UnitAddCircle), sInf {a : ℝ≥0∞ | ∃ J : Finset ℕ, a = J.card ∧
    (∀ j ∈ J, m ≤ j) ∧ ∀ t : UnitAddCircle, ∃ j ∈ J, t ∈ Metric.ball (x j) (1 / (j : ℝ))}
    ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle)))

/-- MathOverflow 485791 asks for finiteness and bounds in the starting index.
The expectation has linear order for all m > 1. The upper constant is explicit. -/
theorem main : ∀ m : ℕ, 1 < m →
    ENNReal.ofReal ((m:ℝ)/2) ≤ expectedSize m ∧ expectedSize m ≤ ENNReal.ofReal (400*(m:ℝ)) := by
  sorry

end OMA.S_mo_485791
