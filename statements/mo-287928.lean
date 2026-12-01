import Mathlib

/-!
# Least-squares estimate of a repeated eigenvalue

Source: https://mathoverflow.net/questions/287928

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For two observed real values a and b, their average is the unique real
number minimizing the sum of squared deviations from them. This gives an
explicit optimality criterion for the proposed eigenvalue estimate; it
does not model the matrix perturbation or establish statistical
optimality under a noise distribution.
-/
namespace OMA.S_mo_287928

theorem main : ∀ (a b x : ℝ),
    (x-a)^2 + (x-b)^2 =
      2*(x-(a+b)/2)^2 + (a-b)^2/2 ∧
    ((a-b)^2/2 ≤ (x-a)^2 + (x-b)^2) ∧
    ((a-b)^2/2 = (x-a)^2 + (x-b)^2 ↔ x = (a+b)/2) := by
  sorry
end OMA.S_mo_287928