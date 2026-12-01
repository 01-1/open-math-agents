import Mathlib

/-! # Inverse Laplace transform dependent on a parameter
https://mathoverflow.net/questions/471518

Counterexample to the reliability of keeping only the finite-pole part.
We specify a quotient with principal part `-a/s`; compare the transforms
and weak limits with and without its missing impulse.
-/
namespace OMA.S_mo_471518
open MeasureTheory Filter Set
open scoped Topology ContDiff

/-- Action of the causal unit step (also evaluated on decaying Laplace kernels). -/
noncomputable def step (φ : ℝ → ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), φ t

noncomputable def kernel (s : ℂ) (t : ℝ) := Complex.exp (-s * (t : ℂ))

theorem main : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 0 ∧
    (∀ s ≠ 0, F s ≠ 0) ∧
    (∀ a s : ℂ, s ≠ 0 → F (s-a) / F s = 1 + (-a) / s) ∧
    (∀ a s : ℂ, 0 < s.re →
      kernel s 0 - a * step (kernel s) = F (s-a) / F s ∧
      -a * step (kernel s) ≠ F (s-a) / F s) ∧
    (∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun a : ℂ => φ 0 - a * step φ) (𝓝 0) (𝓝 (φ 0)) ∧
      Tendsto (fun a : ℂ => -a * step φ) (𝓝 0) (𝓝 0)) := by sorry
end OMA.S_mo_471518
