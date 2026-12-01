import Mathlib

/-! # Simultaneous Linear System
Source: https://mathoverflow.net/questions/134188
-/
namespace OMA.S_mo_134188

theorem main : ∀ (n : ℕ), 0 < n → ∀ (φ : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ),
    ∃ Φ Ω : Fin n → ℝ, (∀ i, Φ i ≠ 0) ∧ (∀ j, Ω j ≠ 0) ∧
      (∀ i, Φ i = ∑ l, φ i l * X l / Ω l) ∧
      (∀ j, Ω j = ∑ l, φ l j * X l / Φ l) := by sorry

end OMA.S_mo_134188
