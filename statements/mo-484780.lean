import Mathlib

/-! # Elementary function with only primes as zeroes
https://mathoverflow.net/questions/484780

A total real elementary expression, allowing a real constant parameter. -/
namespace OMA.S_mo_484780

theorem main : ∃ c : ℝ, ∀ x : ℝ,
  Real.sin (Real.pi*x)^2 + (|x|-x) +
    (|Real.sin (2*Real.pi*c*(8:ℝ)^x)| - Real.sin (2*Real.pi*c*(8:ℝ)^x)) = 0 ↔
      ∃ p : ℕ, p.Prime ∧ x = p := by sorry
end OMA.S_mo_484780
