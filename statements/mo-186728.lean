import Mathlib

/-! # McDiarmid's inequality on normed spaces
Source: https://mathoverflow.net/questions/186728

The proposed extension bounds the norm of the deviation from the vector mean.
The denominator is the sum of coordinate bounds as displayed in the question.
-/
namespace OMA.S_mo_186728
open MeasureTheory ProbabilityTheory

theorem main : ∀ (n : ℕ), 0 < n → ∀ (Ω X M : Type) [MeasurableSpace Ω]
    [MeasurableSpace X] [Nonempty X] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [Nontrivial M]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin n → Ω → X),
    (∀ i, Measurable (Y i)) → iIndepFun Y μ →
    ∀ (f : (Fin n → X) → M), Measurable f → Integrable (fun ω => f (fun i => Y i ω)) μ →
    ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) → 0 < ∑ i, c i →
    (∀ x i a, ‖f x - f (Function.update x i a)‖ ≤ c i) → ∀ t : ℝ, 0 < t →
    μ.real {ω | t < ‖f (fun i => Y i ω) - ∫ z, f (fun i => Y i z) ∂μ‖} ≤
      Real.exp (-2 * t^2 / ∑ i, c i) := by sorry
end OMA.S_mo_186728
