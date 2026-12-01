import Mathlib

/-!
# The Kelly–Ulam reconstruction conjecture

Source: https://en.wikipedia.org/wiki/Reconstruction_conjecture · conjectured by P. J. Kelly (1957)
and S. M. Ulam.

Conjecture: every finite simple graph on at least three vertices is determined up to isomorphism by
its deck, the multiset of vertex-deleted subgraphs.

Credit: @jazspid
-/

namespace OMA.S_mo_514260

open SimpleGraph

/-- The graph obtained from `G` by deleting the vertex `v`: the subgraph induced on the other
vertices. -/
def vertexDeleted {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph {x : V // x ≠ v} :=
  G.induce {x : V | x ≠ v}

/-- The Kelly–Ulam reconstruction conjecture: two graphs on at least three vertices with the same
deck are isomorphic. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      3 ≤ Fintype.card V →
        (∃ φ : V ≃ W, ∀ v : V, Nonempty (vertexDeleted G v ≃g vertexDeleted H (φ v))) →
          Nonempty (G ≃g H) := by
  sorry

end OMA.S_mo_514260
