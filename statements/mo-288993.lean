import Mathlib
/-! # Enumerating pairs of disconnected cliques in a graph
https://mathoverflow.net/questions/288993
-/
namespace OMA.S_mo_288993
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cliquesIn (s : Finset V) : Finset (Finset V) :=
  s.powerset.filter (fun t : Finset V => t.Nonempty ∧ G.IsClique (t : Set V))

def available (a : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ a ∧ ∀ x ∈ a, ¬ G.Adj x y)

/-- Enumerate oriented pairs, by restricting the second search to the common nonneighbors. -/
def enumerate : Finset (Finset V × Finset V) :=
  (cliquesIn G Finset.univ).biUnion fun a =>
    (cliquesIn G (available G a)).image fun b => (a,b)

theorem main : ∀ a b : Finset V, (a,b) ∈ enumerate G ↔
    a.Nonempty ∧ b.Nonempty ∧ G.IsClique (a : Set V) ∧ G.IsClique (b : Set V) ∧
    Disjoint a b ∧ ∀ x ∈ a, ∀ y ∈ b, ¬ G.Adj x y := by sorry
end OMA.S_mo_288993
