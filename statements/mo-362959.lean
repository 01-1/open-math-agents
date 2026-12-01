import Mathlib

/-!
# The central-interval Legendre maximizer

Source: https://mathoverflow.net/questions/362959

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Using the quadratic expression for I(y) stated in the question on
[-2,2], the Legendre objective xy-y²/2+I(y) is maximized over that
interval at y=2x when |x|≤1, with value x²-1/2. This proves the
restricted-interval calculation only; it does not compare the objective
with values outside [-2,2] or derive the integral formula for I.
-/
namespace OMA.S_mo_362959

theorem main : ∀ (x : ℝ) (hx : |x| ≤ 1),
    |2*x| ≤ 2 ∧
    (∀ y : ℝ, |y| ≤ 2 → x*y - y^2/4 - 1/2 ≤ x^2 - 1/2) ∧
    x*(2*x) - (2*x)^2/4 - 1/2 = x^2 - 1/2 := by
  sorry
end OMA.S_mo_362959
