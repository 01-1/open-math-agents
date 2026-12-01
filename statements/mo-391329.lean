import Mathlib
/-! # Half-integer Fourier transform
https://mathoverflow.net/questions/391329

Index a sample at n/2 by its numerator n. The odd subsequence contributes an ordinary DTFT times a half-step phase.
-/
namespace OMA.S_mo_391329
noncomputable def K (x t : ℝ) : ℂ := Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))
theorem main : ∀ (f : ℤ → ℂ) (t : ℝ), Summable (fun n : ℤ => K ((n : ℝ)/2) t * f n) →
 (∑' n : ℤ, K ((n : ℝ)/2) t * f n) = (∑' k : ℤ, K k t * f (2*k)) + (∑' k : ℤ, K ((k : ℝ)+1/2) t * f (2*k+1)) ∧
 (∑' k : ℤ, K ((k : ℝ)+1/2) t * f (2*k+1)) = K (1/2) t * (∑' k : ℤ, K k t * f (2*k+1)) := by sorry
end OMA.S_mo_391329
