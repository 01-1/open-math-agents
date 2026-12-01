import Mathlib

/-! # Smooth approximation of the hinge loss function

Source: https://mathoverflow.net/questions/51370

Is there a polynomial approximation exactly equal to the hinge on the stated
exterior region, for arbitrarily small positive transition radii? A real
polynomial automatically defines a smooth function.
-/
namespace OMA.S_mo_51370

theorem main : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧
    ∃ p : Polynomial ℝ, ∀ x : ℝ, ρ ≤ |x| → p.eval x = max 0 (1 - x) := by sorry

end OMA.S_mo_51370
