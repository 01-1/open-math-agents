import Mathlib

/-! # On a functional equation of Mahler?
Source: https://mathoverflow.net/questions/476225 -/

namespace OMA.S_mo_476225

/-- On the open unit disk, arbitrary solutions are the lacunary series plus a
function constant on common-forward-iterate classes for squaring. Continuous
solutions at zero are precisely the series plus a constant. -/
theorem main :
    (∀ f : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 → f (z ^ 2) = f z - z) ↔
      ∃ g : ℂ → ℂ,
        (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
          (∃ m n : ℕ, z ^ (2 ^ m : ℕ) = w ^ (2 ^ n : ℕ)) → g z = g w) ∧
        (∀ z : ℂ, ‖z‖ < 1 → f z = g z + ∑' n : ℕ, z ^ (2 ^ n : ℕ))) ∧
    (∀ f : ℂ → ℂ,
      (ContinuousAt f 0 ∧ (∀ z : ℂ, ‖z‖ < 1 → f (z ^ 2) = f z - z)) ↔
      (∀ z : ℂ, ‖z‖ < 1 → f z = f 0 + ∑' n : ℕ, z ^ (2 ^ n : ℕ))) := by
  sorry

end OMA.S_mo_476225
