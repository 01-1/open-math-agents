import Mathlib
/-! # Solving Fredholm integral equation in Lp
https://mathoverflow.net/questions/328722
-/
open MeasureTheory Set
namespace OMA.S_mo_328722
theorem main : ∀ (a b : ℝ), a < b → ∀ (p : ENNReal), 1 ≤ p → ∀ (t : ℝ),
  (∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc a b)) ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), f x - t * (∫ y in Icc a b, Real.exp (x-y) * f y) = 1) ↔ t ≠ 1/(b-a) := by sorry
end OMA.S_mo_328722
