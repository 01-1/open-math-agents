import Mathlib
/-! # Turn a growing 1D lattice into a constant size lattice by change of variables
https://mathoverflow.net/questions/424611

A genuine reparametrization covers the original time axis. Even allowing a different surjection and a different constant on each path cannot make the size constant almost surely. Only the one-time Poisson laws of the growth are needed.
-/
namespace OMA.S_mo_424611
open MeasureTheory
open scoped NNReal ENNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (_ : 0 < n) (r : ℝ) (_ : 0 < r) (G : ℝ≥0 → Ω → ℕ),
    (∀ (t : ℝ≥0) (k : ℕ), P {ω | G t ω = k} = ENNReal.ofReal
      ((r * (t : ℝ)) ^ k / k.factorial * Real.exp (-(r * (t : ℝ))))) →
    ¬ ∃ (clock : Ω → ℝ≥0 → ℝ≥0) (c : Ω → ℕ),
      ∀ᵐ ω ∂P, Function.Surjective (clock ω) ∧ ∀ τ, n + G (clock ω τ) ω = c ω := by sorry
end OMA.S_mo_424611
