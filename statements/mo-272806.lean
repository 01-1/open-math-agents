import Mathlib

/-! # Erdös-Renyi Model with prescribed subgraph
https://mathoverflow.net/questions/272806

A binomial random graph with a prescribed graph adjoined is a probability model
that contains the prescribed subgraph almost surely; outside the prescribed edges,
it has the same law as the ordinary binomial random graph.
-/
namespace OMA.S_mo_272806
open MeasureTheory

theorem main : ∀ (V : Type) [Fintype V] (p : unitInterval) (H : SimpleGraph V),
    ∃ μ : Measure (SimpleGraph V), IsProbabilityMeasure μ ∧
      μ {G | H ≤ G} = 1 ∧
      μ.map (fun G => G ⊓ Hᶜ) =
        (SimpleGraph.binomialRandom V p).map (fun G => G ⊓ Hᶜ) := by sorry
end OMA.S_mo_272806
