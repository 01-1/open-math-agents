import Mathlib

/-! # Definition and Convergence of Iteratively Reweighted Least Squares
Source: https://mathoverflow.net/questions/106920

Does convexity and differentiability ensure convergence to a minimizer? `w` denotes the residual-weight function, with the quotient continuously extended to zero. We require positive weights, and even impose bounded slope on the nonnegative residual axis (a robust loss).
-/
namespace OMA.S_mo_106920

theorem main : ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → ℝ) (ρ w : ℝ → ℝ),
    ConvexOn ℝ Set.univ ρ → Differentiable ℝ ρ → ρ 0 = 0 →
    MonotoneOn ρ (Set.Ici 0) → (∃ C, ∀ t ≥ 0, |deriv ρ t| ≤ C) →
    ContinuousAt w 0 → (∀ t ≥ 0, 0 < w t) →
    (∀ t > 0, w t = deriv ρ t / t) →
    ∀ m : ℕ → ℝ, (∀ k, m (k+1) = (∑ i, w |x i - m k| * x i) / (∑ i, w |x i - m k|)) →
    ∃ a, Filter.Tendsto m Filter.atTop (nhds a) ∧ ∀ b : ℝ,
      (∑ i, ρ |x i - a|) ≤ ∑ i, ρ |x i - b| := by sorry

end OMA.S_mo_106920
