import Mathlib
/-! # Consequences of Littlewood-Richardson rule
https://mathoverflow.net/questions/362698

We use the combinatorial Littlewood–Richardson rule for one-row factors (iterated Pieri): the multiplicity counts semistandard fillings of the given content. The cells with any one label form the horizontal strip added at that step.
-/
namespace OMA.S_mo_362698
abbrev Cell (μ : YoungDiagram) := ↥μ.cells

def SS {μ : YoungDiagram} {r : ℕ} (f : Cell μ → Fin r) : Prop :=
  (∀ a b, a.val.1 = b.val.1 → a.val.2 < b.val.2 → f a ≤ f b) ∧
  (∀ a b, a.val.2 = b.val.2 → a.val.1 < b.val.1 → f a < f b)

def content {μ : YoungDiagram} {r : ℕ} (f : Cell μ → Fin r) (k : Fin r) : ℕ :=
  (Finset.univ.filter (fun a => f a = k)).card

noncomputable def multiplicity (μ : YoungDiagram) {r : ℕ} (w : Fin r → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Cell μ → Fin r => SS f ∧ content f = w)).card

theorem main : ∀ (r : ℕ) (μ : YoungDiagram),
    (∃ w : Fin r → ℕ, ∑ k, w k = μ.cells.card ∧ multiplicity μ w ≠ 0) ↔ μ.colLen 0 ≤ r := by sorry
end OMA.S_mo_362698
