import Mathlib

/-! # A Combinatorial Problem on Extremal Set Theory
https://mathoverflow.net/questions/258556

A sufficient parameter range, allowing sublinear `c`.
-/
namespace OMA.S_mo_258556

theorem main : ∀ n a b c : ℕ, 0 < a → 0 < b → b ≤ a + 1 → a ≤ c → c ≤ n →
    ∃ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = a) ∧
      (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ (symmDiff S U).card) ∧
      ∀ T : Finset (Fin n), c ≤ T.card → ∃ S ∈ F, a ≤ 2 * (S ∩ T).card := by sorry
end OMA.S_mo_258556
