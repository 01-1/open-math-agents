import Mathlib

/-!
# Point mass in the log-concave decay question

Source: https://mathoverflow.net/questions/387490

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a Dirac probability measure, the mean of the infimum of the shifted
moment generating function is exactly one. Thus a universal upper bound
strictly below one must exclude point masses. The log-concavity of the
Dirac measure itself is not formalized here.
-/
namespace OMA.S_mo_387490

open MeasureTheory

theorem main : ∀ (a : ℝ),
    (∫ x, sInf (Set.range (fun c : ℝ =>
      ∫ t, Real.exp (c * (t-x)) ∂(Measure.dirac a))) ∂(Measure.dirac a)) = 1 := by
  sorry
end OMA.S_mo_387490