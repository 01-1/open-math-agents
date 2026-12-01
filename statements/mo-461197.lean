import Mathlib

open InnerProductSpace

/-!
# A harmonic function with one exceptional boundary point

Source: https://mathoverflow.net/questions/461197

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

On the open unit disk, the real part of (1+z)/(1−z) is harmonic and equals
1 at the origin. It extends continuously with value zero to each boundary
point except z=1. Thus allowing one exceptional boundary point does not in
general preserve the maximum principle without an additional hypothesis.
-/
namespace OMA.S_mo_461197

noncomputable def poisson (z : ℂ) : ℝ := ((1+z)/(1-z)).re

theorem main :
    (∀ z : ℂ, ‖z‖ < 1 → HarmonicAt poisson z) ∧ poisson 0 = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ContinuousAt poisson z ∧ poisson z = 0) := by
  sorry
end OMA.S_mo_461197