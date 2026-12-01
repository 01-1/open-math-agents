import Mathlib

/-! # Non-atomicity of submeasures associated to analytic P-ideals
https://mathoverflow.net/questions/278070

Index the positive integers starting at zero (index `k` denotes `k+1`).
The monotone prefix and antitone tail limits are their supremum and infimum.
-/
namespace OMA.S_mo_278070
open Set
open scoped ENNReal

noncomputable def tailNorm (φ : Set ℕ → ℝ≥0∞) (A : Set ℕ) : ℝ≥0∞ :=
  ⨅ n : ℕ, φ (A \ Iio n)

theorem main : ∀ φ : Set ℕ → ℝ≥0∞, φ ∅ = 0 → Monotone φ →
    (∀ S T, φ (S ∪ T) ≤ φ S + φ T) →
    (∀ S, φ S = ⨆ n : ℕ, φ (S ∩ Iio n)) →
    ∀ A, 0 < tailNorm φ A → tailNorm φ A ≤ φ A → φ A < ⊤ →
      ∃ B ⊆ A, 0 < tailNorm φ B ∧ tailNorm φ B < tailNorm φ A := by sorry
end OMA.S_mo_278070
