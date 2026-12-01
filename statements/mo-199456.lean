import Mathlib
/-! # Multivariate ML inequality and holomorphic functions on the closed unit ball
https://mathoverflow.net/questions/199456
-/
namespace OMA.S_mo_199456
abbrev V (n : ℕ) := Fin n → ℂ
def ball (n : ℕ) := {z : V n | ∑ i, ‖z i‖ ^ 2 ≤ 1}
/-- Successive coordinate derivatives, with the multi-index recorded by the multiplicities in the list. -/
noncomputable def partials {n : ℕ} : List (Fin n) → (V n → ℂ) → V n → ℂ
| [], f => f
| i :: l, f => partials l (fun z => deriv (fun t : ℂ => f (Function.update z i t)) (z i))
theorem main : ∀ (n : ℕ), 0 < n → ∀ C : ℝ, 0 ≤ C → (∀ (f : V n → ℂ), AnalyticOnNhd ℂ f (ball n) → ∀ l : List (Fin n), ‖partials l f 0‖ / (∏ i : Fin n, (l.count i).factorial : ℕ) ≤ C ^ l.length * sSup (norm ∘ f '' ball n)) → Real.sqrt n ≤ C := by sorry
end OMA.S_mo_199456
