import Mathlib
/-! # Graphs and hypercubes
https://mathoverflow.net/questions/34949

We use subgraph inclusion of oriented graphs. A vertex is a position in a diagram;
its object label need not distinguish it from other positions. Subsets encode the
positions with bit one. -/
namespace OMA.S_mo_34949

def CubeArrow {n : ℕ} (a b : Finset (Fin n)) : Prop :=
  ∃ i, i ∉ a ∧ b = insert i a

theorem main : ∀ (V E L : Type) [Finite V] [Finite E] (label : V → L)
    (src dst : E → V),
    (∀ v, ¬ Relation.TransGen (fun a b => ∃ e, src e = a ∧ dst e = b) v v) →
    ∃ (n : ℕ) (f : V ↪ Finset (Fin n)) (cubeLabel : Finset (Fin n) → L),
      (∀ v, cubeLabel (f v) = label v) ∧
      (∀ e, CubeArrow (f (src e)) (f (dst e))) ∧
      Function.Injective (fun e => (f (src e), f (dst e))) := by sorry
end OMA.S_mo_34949
