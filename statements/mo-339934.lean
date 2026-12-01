import Mathlib
/-! # Are almost all continuous functions nowhere differentiable?
Source: https://mathoverflow.net/questions/339934

We ask for a translation-invariant Borel measure making the nowhere differentiable functions a measurable event of measure one. Differentiability is relative to the closed interval (one-sided at its endpoints).
-/
namespace OMA.S_mo_339934
open MeasureTheory Set
abbrev I := Set.Icc (0 : ℝ) 1
abbrev E := C(I, ℝ)
local instance : MeasurableSpace E := borel E

def nd : Set E := {f | ∀ x : I, ¬ ∃ g : ℝ → ℝ, (∀ y : I, g y = f y) ∧ DifferentiableWithinAt ℝ g (Icc 0 1) x}

theorem main : ∃ μ : Measure E, μ.IsAddLeftInvariant ∧ MeasurableSet nd ∧ μ nd = 1 := by sorry
end OMA.S_mo_339934
