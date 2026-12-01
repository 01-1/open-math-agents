import Mathlib

namespace OMA.S_mo_468782

open MeasureTheory
open scoped Interval

/-- Discretization of oscillating integral.
https://mathoverflow.net/questions/468782

The weight of each right-endpoint sample is the integral of the known
kernel over its cell. The error estimate uses a Lipschitz bound for the
unknown amplitude on the integration interval. No bound on the rate of
oscillation of the kernel is needed. -/
theorem main :
    ∀ (N : ℕ) (a : ℝ) (g f : ℝ → ℝ) (L M : ℝ),
      0 < N → 0 < a → Continuous g → ContDiff ℝ ⊤ f →
      0 ≤ L → 0 ≤ M →
      (∀ x ∈ Set.Icc 0 (a * N), ∀ y ∈ Set.Icc 0 (a * N),
        |f x - f y| ≤ L * |x - y|) →
      (∀ x ∈ Set.Icc 0 (a * N), |g x| ≤ M) →
      |(∫ x in (0 : ℝ)..(a * N), g x * f x) -
        ∑ n ∈ Finset.range N, f (a * (n + 1 : ℕ)) *
          (∫ x in (a * n)..(a * (n + 1 : ℕ)), g x)| ≤
        M * L * a * (a * N) := by sorry

end OMA.S_mo_468782
