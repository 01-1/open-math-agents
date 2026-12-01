import Mathlib

/-! # Integral involving a Meijer-G function
https://mathoverflow.net/questions/190560

It suffices to consider the `k = 1` subfamily. On `0 < z < 1` the standard
beta-kernel formula for `G^{1,0}_{1,1}(z | a ; b)` is
`z^b (1-z)^(a-b-1) / Γ(a-b)` (for `a > b`). Its Mellin transform is the
beta integral divided by `Γ(a-b)`, i.e. `Γ(s+b)/Γ(s+a)`. Only this branch
enters the integral; the value at the single endpoint is immaterial.
-/
namespace OMA.S_mo_190560
open Filter
noncomputable def G11 (a b z : ℝ) : ℝ := z ^ b * (1-z) ^ (a-b-1) / Real.Gamma (a-b)

/-- An entire family of admissible parameters for which the improper integral
is minus infinity, so there is no general finite answer. -/
theorem main : ∀ (α b : ℝ), 0 < α → 0 < b →
  Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, Real.log ((1 + α*x) * G11 (b+1) b (Real.exp (-x)))) atTop atBot := by sorry
end OMA.S_mo_190560
