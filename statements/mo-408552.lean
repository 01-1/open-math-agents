import Mathlib
/-! # Integral of the radius of curvature of a unit-speed plane curve
https://mathoverflow.net/questions/408552

Geometric interpretation: draw the signed radius of curvature in the tangent direction from a fixed pole. The integral equals twice the oriented sector area swept by this polar radius vector (area counted with multiplicity).
-/
namespace OMA.S_mo_408552

def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem main : ∀ (g T A : ℝ → ℝ × ℝ) (k : ℝ → ℝ) (a b : ℝ), a < b →
    (∀ s, HasDerivAt g (T s) s) → (∀ s, HasDerivAt T (A s) s) →
    (∀ s, (T s).1 ^ 2 + (T s).2 ^ 2 = 1) →
    (∀ s, k s = cross (T s) (A s)) →
    (∀ s ∈ Set.Icc a b, k s ≠ 0) → Differentiable ℝ k →
    let P := fun s => (k s)⁻¹ • T s
    (∫ s in a..b, 1 / k s) = 2 * (∫ s in a..b, cross (P s) (deriv P s) / 2) := by sorry
end OMA.S_mo_408552
