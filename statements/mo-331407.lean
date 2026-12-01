import Mathlib
/-! # A bound using Cauchy formula
https://mathoverflow.net/questions/331407

A finite recursive majorant from the product rule; a,b are signed exponents and p,q are the coefficients of the affine logarithmic factor. -/
namespace OMA.S_mo_331407

noncomputable def bound (t u : ℝ) : ℕ → ℤ → ℤ → ℝ → ℝ → ℝ
  | 0, a, b, p, q => |(1-u)^a * (1-u*t)^b * (p * Real.log (1-u) + q)|
  | k+1, a, b, p, q => bound t u k (a-1) b (-(a:ℝ)*p) (-(a:ℝ)*q-p) + bound t u k a (b-1) (-(b:ℝ)*t*p) (-(b:ℝ)*t*q)

theorem main : ∀ (t u : ℝ) (n : ℕ), 0 < t → t < 1 → 0 < u → u < 1 → 2 ≤ n → |iteratedDeriv n (fun x : ℝ => (1-x)^n * Real.log (1-x) / (1-x*t)^(n+1)) u| ≤ bound t u n n (-((n:ℤ)+1)) 1 0 := by sorry
end OMA.S_mo_331407
