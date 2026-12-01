import Mathlib
/-! # What transformations preserve the von Mises distribution?
https://mathoverflow.net/questions/173099

Use degree-one bijective lifts of circle maps. The normalizer is the integral
representation of `2π I₀(k)`. Allow arbitrary source and target parameters.
-/
namespace OMA.S_mo_173099
noncomputable def w (k m x : ℝ) := Real.exp (k * Real.cos (x-m))
noncomputable def Z (k m : ℝ) := ∫ x in 0..2*Real.pi, w k m x
theorem main : ∀ (a b u v : ℝ), 0 < a → 0 < b → ∃ T : ℝ → ℝ, Function.Bijective T ∧ (∀ x, T (x+2*Real.pi) = T x + 2*Real.pi) ∧ ∀ x, DifferentiableAt ℝ T x ∧ |deriv T x| * (w b v (T x) / Z b v) = w a u x / Z a u := by sorry
end OMA.S_mo_173099
