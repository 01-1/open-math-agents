import Mathlib
/-! # When is the map X^I → X × X open onto its image?
https://mathoverflow.net/questions/281615

A sufficient product condition: a totally disconnected parameter space times a real normed vector space. The parameter space need not be locally path-connected.
-/
namespace OMA.S_mo_281615

def endpoints {X : Type*} [TopologicalSpace X] (p : C(unitInterval, X)) : X × X := (p 0, p 1)

theorem main : ∀ (D E : Type*) [TopologicalSpace D] [TotallyDisconnectedSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E],
    IsOpenMap (Set.rangeFactorization (endpoints (X := D × E))) := by sorry
end OMA.S_mo_281615
