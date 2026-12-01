import Mathlib
/-! # Functions such that the integral of the Fourier transform is non-negative?
https://mathoverflow.net/questions/483191

A physical-space test using the integrated character kernels of finite intervals.
Nonnegative complex quantities are understood to be real and nonnegative.
-/
open MeasureTheory Set Filter FourierTransform
namespace OMA.S_mo_483191
noncomputable def kernel (a b u : ℝ) : ℂ := ∫ t in Icc a b, (Real.fourierChar (-(u*t)) : ℂ)
theorem main : ∀ (f : ℝ → ℝ) (_ : Integrable f) (_ : Integrable (𝓕 (fun u => (f u : ℂ)))),
  (∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧ (∫ t in Iic x, 𝓕 (fun u => (f u : ℂ)) t) = (r : ℂ)) ↔
  (∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n : ℕ => ∫ u, kernel (-(n : ℝ)) x u * (f u : ℂ)) atTop (nhds (r : ℂ))) := by sorry
end OMA.S_mo_483191
