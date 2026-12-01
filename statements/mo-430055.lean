import Mathlib

/-! # Right spectral gap of vector of two independent Markov chains
Source: https://mathoverflow.net/questions/430055

Finite-state version of the proposed positivity implication, with uniform stationary
law. The quadratic-form criterion is the variational characterization for the
additive symmetrization; uniform normalization cancels on both sides.
-/
namespace OMA.S_mo_430055

 def HasRightGap {α : Type} [Fintype α] (P : α → α → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ f : α → ℝ, (∑ i, f i) = 0 →
    δ * (∑ i, f i ^ 2) ≤ (∑ i, f i ^ 2) - ∑ i, f i * ∑ j, P i j * f j

 def independent {α : Type} (P : α → α → ℝ) (i j : α × α) : ℝ :=
  P i.1 j.1 * P i.2 j.2

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ P : Fin n → Fin n → ℝ,
    (∀ i j, 0 ≤ P i j) → (∀ i, (∑ j, P i j) = 1) →
    (∀ j, (∑ i, P i j) = 1) → HasRightGap P → HasRightGap (independent P) := by sorry
end OMA.S_mo_430055
