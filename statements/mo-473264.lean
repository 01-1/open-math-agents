import Mathlib

/-! # Garnir elements basic question
https://mathoverflow.net/questions/473264

A tableau is encoded by the bijection `pos` from its labels to cells
(column, row in that column). Column heights decrease weakly. Relabelling
by `σ` sends the position map to `pos ∘ σ.symm`.
-/
namespace OMA.S_mo_473264

theorem main : ∀ {n k : ℕ} (h : Fin k → ℕ), Antitone h →
    ∀ (pos : Fin n ≃ (Σ c : Fin k, Fin (h c))) (j l : Fin k), l.val = j.val + 1 →
    ∀ (A B : Finset (Fin n)), (∀ x ∈ A, (pos x).1 = j) →
      (∀ x ∈ B, (pos x).1 = l) → h j < (A ∪ B).card →
    ∀ σ : Equiv.Perm (Fin n), (∀ x, (pos (σ x)).1 = (pos x).1) →
      ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, a ≠ b ∧
        (pos (σ.symm a)).2.val = (pos (σ.symm b)).2.val := by sorry

end OMA.S_mo_473264
