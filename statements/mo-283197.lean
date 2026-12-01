import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Is the Evasiveness Conjecture strong enough to constructively imply the negation of the Pizzazz-conjecture?

Source: https://mathoverflow.net/questions/283197

The Evasiveness Conjecture quantifies over all finite vertex counts and all
isomorphism-invariant, nonconstant, edge-deletion-closed graph properties.
Every correct deterministic edge-query tree for such a property must make
at least one query per possible edge on some input graph.

The Pizzazz-conjecture asserts edge-deletion closure for every vertex count
and every dimension. A representation assigns unit vectors in real Euclidean
space, with orthogonality exactly on edges and with no two distinct vertices
assigned parallel or antiparallel vectors. This is the convention in the
linked question at https://mathoverflow.net/questions/283180.

The conclusion asks for an explicit witness to failure of that closure,
encoding the question's informal constructive requirement. The dimensions
and vertex counts in the conjectures range over all natural numbers.
-/

namespace OMA.S_mo_283197

open scoped InnerProductSpace

/-- A deterministic decision tree queries unordered pairs of distinct vertices,
written with the smaller endpoint first. -/
inductive EdgeDecisionTree (n : ℕ)
  | leaf (answer : Bool)
  | query (i j : Fin n) (ordered : i < j) (present absent : EdgeDecisionTree n)

/-- Run the tree on an input graph and count the queries along the resulting path. -/
noncomputable def EdgeDecisionTree.run {n : ℕ} (G : SimpleGraph (Fin n)) :
    EdgeDecisionTree n → Bool × ℕ := by
  classical
  exact fun
    | .leaf answer => (answer, 0)
    | .query i j _ present absent =>
        let result := if G.Adj i j then run G present else run G absent
        (result.1, result.2 + 1)

def EvasivenessConjecture : Prop :=
  ∀ (n : ℕ) (P : SimpleGraph (Fin n) → Prop),
    (∀ {G H : SimpleGraph (Fin n)}, (G ≃g H) → (P G ↔ P H)) →
    (∃ G, P G) → (∃ G, ¬ P G) →
    (∀ {G H}, H ≤ G → P G → P H) →
    ∀ tree : EdgeDecisionTree n,
      (∀ G, (tree.run G).1 = true ↔ P G) →
      ∃ G, n.choose 2 ≤ (tree.run G).2

def HasFaithfulOrthogonalRepresentation {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖v i‖ = 1) ∧
    (∀ i j, G.Adj i j ↔ ⟪v i, v j⟫_ℝ = 0) ∧
    (∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≠ 1)

/-- The Evasiveness Conjecture implies a counterexample to the Pizzazz-conjecture. -/
theorem main : EvasivenessConjecture →
    ∃ (n d : ℕ) (G H : SimpleGraph (Fin n)), H ≤ G ∧
      HasFaithfulOrthogonalRepresentation d G ∧ ¬ HasFaithfulOrthogonalRepresentation d H := by
  sorry

end OMA.S_mo_283197
