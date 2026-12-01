import Mathlib
/-! # Comparison of sum of vectors and exponential map on a Riemannian manifold
https://mathoverflow.net/questions/408739
-/
noncomputable section
namespace OMA.S_mo_408739
/-- Ambient coordinates (time, space, space) for the hyperboloid model of curvature −1. -/
abbrev Ambient := ℝ × ℝ × ℝ
def lorentz (x y : Ambient) : ℝ := -x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2
def OnPlane (x : Ambient) : Prop := 0 < x.1 ∧ lorentz x x = -1
def speed (v : Ambient) : ℝ := Real.sqrt (lorentz v v)
/-- Hyperboloid exponential map on tangent vectors. -/
def expMap (x v : Ambient) : Ambient :=
  if speed v = 0 then x else Real.cosh (speed v) • x + (Real.sinh (speed v) / speed v) • v
/-- Parallel transport along the unique geodesic from x to y. -/
def transport (x y v : Ambient) : Ambient :=
  v + (lorentz y v / (1 - lorentz x y)) • (x + y)
def hdist (x y : Ambient) : ℝ := Real.arcosh (-lorentz x y)
/-- Three steps in the hyperbolic plane, with zero radial transported sum, can
have arbitrarily large endpoint distance. Thus no finite upper bound depending
only on that norm and the curvature bounds exists, even with n fixed. -/
theorem main : ∀ R : ℝ, ∃ p₀ p₁ p₂ p₃ u₀ u₁ u₂ : Ambient,
    OnPlane p₀ ∧ OnPlane p₁ ∧ OnPlane p₂ ∧ OnPlane p₃ ∧
    lorentz p₀ u₀ = 0 ∧ lorentz p₁ u₁ = 0 ∧ lorentz p₂ u₂ = 0 ∧
    p₁ = expMap p₀ u₀ ∧ p₂ = expMap p₁ u₁ ∧ p₃ = expMap p₂ u₂ ∧
    u₀ + transport p₁ p₀ u₁ + transport p₂ p₀ u₂ = 0 ∧
    R < hdist p₀ p₃ := by sorry
end OMA.S_mo_408739
