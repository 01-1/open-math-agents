import Mathlib
/-! # Growth of the constants from the Stone-Weierstrass Theorem
https://mathoverflow.net/questions/442523 -/
namespace OMA.S_mo_442523
open scoped BigOperators
 theorem main : ∃ U : ℝ → NNReal → ℕ → ℝ, ∀ (N : ℝ) (L : NNReal) (n : ℕ), 0 < n → ∀ f : C(unitInterval, ℝ), LipschitzWith L f → ‖f‖ < N → ∃ p : Polynomial ℝ, (∀ x : unitInterval, |f x - p.eval x.val| < 1 / (n : ℝ)) ∧ (∑ i ∈ p.support, |p.coeff i|) < U N L n := by sorry
end OMA.S_mo_442523
