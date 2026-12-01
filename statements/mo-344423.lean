import Mathlib

/-! # About p-laplacian and variations
https://mathoverflow.net/questions/344423

Use the non-divergence formula at nonzero gradient jets. Uniform ellipticity requires the same two constants for every such jet and every positive semidefinite Hessian increment.
-/
namespace OMA.S_mo_344423
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def G {n : ℕ} (p γ : ℝ) (y : E n) (M : Mat n) : ℝ :=
  ‖y‖ ^ γ * (‖y‖ ^ (p-2) * (M.trace + (p-2) * ∑ i, ∑ j, (y i / ‖y‖) * (y j / ‖y‖) * M i j))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (p γ : ℝ), 2 ≤ p → -1 < γ →
  ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ (y : E n), y ≠ 0 → ∀ (M N : Mat n),
    M.IsSymm → N.PosSemidef → l * N.trace ≤ G p γ y (M+N) - G p γ y M ∧
      G p γ y (M+N) - G p γ y M ≤ L * N.trace := by sorry
end OMA.S_mo_344423
