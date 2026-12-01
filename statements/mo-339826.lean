import Mathlib

/-!
# Edge orientation of finite triangle-free graphs
Source: https://mathoverflow.net/questions/339826

A sufficient condition is an ordered-pair labelling: label each vertex by an
arc (a,b), a ≠ b, so that adjacent arcs compose in at least one order. This
includes proper three-colourings (use the arcs of a directed triangle). It
also includes all shift graphs: vertices are pairs i < j, joined when they
compose. These triangle-free graphs have unbounded chromatic number: in a
k-colouring the sets of colours on pairs starting at each index must all be
different (for i < j the colour of (i,j) occurs at i but not at j).
-/
namespace OMA.S_mo_339826

def PairLabelling {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b : V → ℕ, (∀ v, a v ≠ b v) ∧
    ∀ ⦃u v⦄, G.Adj u v → b u = a v ∨ b v = a u

def Orientation {V : Type*} (G : SimpleGraph V) (R : V → V → Prop) : Prop :=
  (∀ u v, R u v → G.Adj u v) ∧
  (∀ u v, G.Adj u v → R u v ∨ R v u) ∧ (∀ u v, R u v → ¬ R v u)

/-- The entries 0,...,2p are the distinct vertices; the last edge closes the cycle. -/
def BadCycle {V : Type*} (G : SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∃ (p : ℕ) (x : ℕ → V), 0 < p ∧ Set.InjOn x (Set.Iic (2*p)) ∧
    (∀ i, i < 2*p → G.Adj (x i) (x (i+1))) ∧ G.Adj (x (2*p)) (x 0) ∧
    ∀ i, i < p → R (x (2*i)) (x (2*i+1)) ∧ R (x (2*i+2)) (x (2*i+1))

theorem main : ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  PairLabelling G → ∃ R, Orientation G R ∧ ¬ BadCycle G R := by sorry
end OMA.S_mo_339826
