import Mathlib
/-! # Maximal connected subtopologies
https://mathoverflow.net/questions/316767 -/
namespace OMA.S_mo_316767

theorem main : ∀ (X : Type) [Nonempty X] (t : TopologicalSpace X), ∃ c : TopologicalSpace X, t ≤ c ∧ @ConnectedSpace X c ∧ ∀ d : TopologicalSpace X, t ≤ d → d ≤ c → @ConnectedSpace X d → c = d := by sorry
end OMA.S_mo_316767
