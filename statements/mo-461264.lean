import Mathlib

/-! # A variant of the social golfer problem and the Kirkman schoolgirl problem
https://mathoverflow.net/questions/461264

Partitions are encoded by surjective block labels; they are distinct when their
same-block relations differ. The range `2 ≤ k < n` is the range admitting
two distinct partitions.
-/
namespace OMA.S_mo_461264

theorem main : ∀ n k : ℕ, 2 ≤ k → k < n →
    ((∀ p q : Fin n → Fin k, Function.Surjective p → Function.Surjective q →
      (¬ ∀ x y, p x = p y ↔ q x = q y) →
      ∃ x y, x ≠ y ∧ p x = p y ∧ q x = q y) ↔ k*k < n) := by sorry

end OMA.S_mo_461264
