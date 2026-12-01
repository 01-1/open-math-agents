import Mathlib

/-!
# The Fan–Raspaud conjecture

Source: https://www.openproblemgarden.org/op/fan_raspaud_conjecture · G. Fan and A. Raspaud,
*Fulkerson's conjecture and circuit covers*, J. Combin. Theory Ser. B 61 (1994).

Conjecture: every bridgeless cubic graph contains three perfect matchings with no edge in common.

Credit: @jazspid
-/

namespace OMA.S_mo_152033

open SimpleGraph

/-- The Fan–Raspaud conjecture: in a bridgeless cubic graph there are three perfect matchings
whose edge sets have empty triple intersection. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
        (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
          ∃ M₁ M₂ M₃ : G.Subgraph,
            M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧ M₃.IsPerfectMatching ∧
              M₁.edgeSet ∩ M₂.edgeSet ∩ M₃.edgeSet = ∅ := by
  sorry

end OMA.S_mo_152033
