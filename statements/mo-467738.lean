import Mathlib

/-!
# Stabilized ODE tracing of a regular algebraic equation

Source: https://mathoverflow.net/questions/467738

Add the residual feedback term `-κ F / Fₓ` to the tracing ODE.
The residual follows an explicit variation-of-constants formula,
including errors in the initial condition and a forcing error in the
numerical derivative. A lower bound on `Fₓ` between the computed
point and an exact root converts the residual into a root error bound.
-/

namespace OMA.S_mo_467738

abbrev Derivative := ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)

def dx (D : Derivative) (x t : ℝ) : ℝ := D (x, t) (1, 0)
def dt (D : Derivative) (x t : ℝ) : ℝ := D (x, t) (0, 1)

theorem main : ∀ (F : ℝ × ℝ → ℝ) (D : Derivative) (x e : ℝ → ℝ) (κ : ℝ),
    (∀ z, HasFDerivAt F (D z) z) → Continuous D →
    Differentiable ℝ x → Continuous e →
    (∀ t, dx D (x t) t ≠ 0) →
    (∀ t, deriv x t = -(dt D (x t) t + κ * F (x t, t)) / dx D (x t) t + e t) →
    (∀ t, F (x t, t) = Real.exp (-(κ * t)) *
      (F (x 0, 0) + ∫ s in 0..t, Real.exp (κ * s) * dx D (x s) s * e s)) ∧
    (∀ (t y m : ℝ), 0 < m → F (y, t) = 0 →
      (∀ z ∈ Set.uIcc (x t) y, m ≤ dx D z t) →
      |x t - y| ≤ |F (x t, t)| / m) := by
  sorry

end OMA.S_mo_467738
