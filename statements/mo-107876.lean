import Mathlib

/-! # Sigma-compactness in Furstenberg's paper
Source: https://mathoverflow.net/questions/107876

In a metric flow, distality means that for each distinct pair there is a
positive lower bound for the distances of all simultaneous translates.
-/
namespace OMA.S_mo_107876

theorem main : ∀ (T X : Type) [Group T] [TopologicalSpace T] [T2Space T]
    [IsTopologicalGroup T] [LocallyCompactSpace T] [MetricSpace X] [CompactSpace X]
    [Nontrivial X] [MulAction T X] [ContinuousSMul T X],
    (∀ x y : X, x ≠ y → ∃ ε : ℝ, 0 < ε ∧ ∀ t : T, ε ≤ dist (t • x) (t • y)) →
    SigmaCompactSpace T := by sorry

end OMA.S_mo_107876
