import Mathlib
/-! # Generating totally balanced hypergraphs on n vertices
https://mathoverflow.net/questions/494933 -/
namespace OMA.S_mo_494933
abbrev Edge (n : ℕ) := Finset (Fin n)
/-- Incidences along a cyclically ordered set of vertices and edges. -/
def Pattern {n k : ℕ} (H : List (Edge n)) (v : Fin k → Fin n) (e : Fin k → Edge n) : Prop :=
  Function.Injective v ∧ (∀ j, e j ∈ H) ∧ ∀ i j, (v i ∈ e j ↔ i = j ∨ i.val = (j.val + 1) % k)
def Balanced {n : ℕ} (H : List (Edge n)) : Prop :=
  ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ v e, Pattern H (k := k) v e
instance {n k : ℕ} (H : List (Edge n)) (v : Fin k → Fin n) (e : Fin k → Edge n) : Decidable (Pattern H v e) := by unfold Pattern Function.Injective; infer_instance
/-- Exhaustive labeled generator, returning lists of hyperedges. -/
def generate (n : ℕ) : List (List (Edge n)) :=
  (((List.finRange n).sublists.map List.toFinset).sublists).filter fun H => decide (¬ ∃ k : Fin (n+1), 3 ≤ k.val ∧ ∃ (v : Fin k.val → Fin n) (e : Fin k.val → Edge n), Pattern H v e)
theorem main : ∀ n (H : List (Edge n)), Balanced H ↔ ∃ G ∈ generate n, G.toFinset = H.toFinset := by sorry
end OMA.S_mo_494933
