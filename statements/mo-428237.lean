import Mathlib

/-! # Functional inverse problem based on a variational principle
Source: https://mathoverflow.net/questions/428237 -/

namespace OMA.S_mo_428237

noncomputable def lagrangian (σ : ℝ) (f : ℝ → ℝ) (v x : ℝ) : ℝ :=
  (σ ^ 2)⁻¹ * (f x - v) ^ 2 - deriv f x

noncomputable def action (σ : ℝ) (f : ℝ → ℝ) (a b : ℝ) (z : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, lagrangian σ f (deriv z t) (z t)

def admissible (a b x₀ x₁ : ℝ) (z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 z ∧ z a = x₀ ∧ z b = x₁

def minimizes (σ : ℝ) (f : ℝ → ℝ) (a b x₀ x₁ : ℝ) (z : ℝ → ℝ) : Prop :=
  admissible a b x₀ x₁ z ∧
    ∀ w : ℝ → ℝ, admissible a b x₀ x₁ w → action σ f a b z ≤ action σ f a b w

/-- The drift cannot be identified from fixed-endpoint minimizing trajectories:
two distinct smooth drifts give identical minimizers for every interval and
all endpoint data. -/
theorem main : ∀ σ : ℝ, 0 < σ →
    ∃ f g : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ f ≠ g ∧
      ∀ a b x₀ x₁ : ℝ, a < b → ∀ z : ℝ → ℝ,
        minimizes σ f a b x₀ x₁ z ↔ minimizes σ g a b x₀ x₁ z := by
  sorry

end OMA.S_mo_428237
