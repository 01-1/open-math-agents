import Mathlib

/-! # Taylor's theorem for embedded manifolds
https://mathoverflow.net/questions/384150

Counterexample formulation on the standard embedded Riemannian unit circle in ℂ.
In arclength coordinate at 1, the tangent inclusion sends a to a*i. The
unit-speed geodesic is g(t)=exp(it); acceleration, hence the normal quadratic
form on tangent coordinate w, is w²*g''(0). We assert failure at arbitrarily
short times, not merely failure at one particular step size.
-/
namespace OMA.S_mo_384150

noncomputable def g (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

theorem main : (∀ t, ‖g t‖ = 1 ∧ ‖deriv g t‖ = 1 ∧ deriv (deriv g) t = -g t) ∧
    ∀ C : ℝ, 0 < C → ∃ t : ℝ, 0 < t ∧ t < C ∧
      ∀ w : ℝ, |w| ≤ 1 → g t ≠ g 0 + t • deriv g 0 + (t^2 / 2 * w^2) • deriv (deriv g) 0 := by sorry

end OMA.S_mo_384150
