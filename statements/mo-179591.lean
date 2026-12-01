import Mathlib

/-! # Cover a set with balls centered at smooth functions (Ascoli theorem)
Source: https://mathoverflow.net/questions/179591

Starting from the relative compactness in `C(M, ℝ)` furnished by Ascoli,
no special shape of the relatively compact family is needed. In particular
it may be the smooth functions in the indicated open C¹-neighborhood of 1.
-/
namespace OMA.S_mo_179591
open Set Manifold
open scoped ContDiff

theorem main : ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [MetricSpace M] [CompleteSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (A : Set C(M, ℝ)),
    (∀ f ∈ A, ContMDiff I 𝓘(ℝ, ℝ) ∞ f) → IsCompact (closure A) →
    ∀ r : ℝ, 0 < r → ∃ F : Finset C(M, ℝ),
      (∀ f ∈ F, f ∈ A ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ f) ∧
      A ⊆ ⋃ f ∈ F, Metric.ball f r := by sorry
end OMA.S_mo_179591
