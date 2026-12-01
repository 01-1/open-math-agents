import Mathlib

/-! # How can a correlation structure for a stochastic process not correspond to a Toeplitz matrix?
Source: https://mathoverflow.net/questions/322988

The unnormalized correlation structure (diagonal σ²) is a covariance matrix.
The same displayed matrix is assumed to describe every three-time window.
-/
namespace OMA.S_mo_322988
open MeasureTheory ProbabilityTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → Ω → ℝ), (∀ t, MemLp (X t) 2 μ) → ∀ σ a b c : ℝ,
    (∀ (t : ℤ) (i j : Fin 3), covariance (X (t + (i.val : ℤ))) (X (t + (j.val : ℤ))) μ =
      (!![σ^2, a, b; a, σ^2, c; b, c, σ^2] : Matrix (Fin 3) (Fin 3) ℝ) i j) →
    a = c := by sorry
end OMA.S_mo_322988
