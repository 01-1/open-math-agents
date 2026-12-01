import Mathlib

/-! # Local fractional Sobolev inequality
https://mathoverflow.net/questions/189314 -/

namespace OMA.S_mo_189314
open scoped NNReal ENNReal
/-- Spectral-measure disproof: `μ` is the scalar spectral measure of the fixed
smooth test function for the positive cutoff operator, `a = |u(0)| > 0`.
Its moment of order `n/2 + 2` is finite (in dimension four this is just the
squared norm of the twice-applied differential operator on a test function).
The squared fractional norms are the moments appearing on the right. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (μ : MeasureTheory.Measure ℝ≥0),
    ∀ [MeasureTheory.IsFiniteMeasure μ], ∀ (a : ℝ), 0 < a →
    (∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ ((n : ℝ) / 2 + 2)) ∂μ) < ⊤ →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ENNReal.ofReal (C ^ 2 * a ^ 2 / ε) ≤
        ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ ((n : ℝ) / 2 + 2 * ε)) ∂μ := by
  sorry

end OMA.S_mo_189314
