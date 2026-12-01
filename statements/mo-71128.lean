import Mathlib

/-! # Amortized analysis of data structure via potential function
Source: https://mathoverflow.net/questions/71128
-/
namespace OMA.S_mo_71128

/-- A legal single operation, with actual cost and comparison charge (e.g. f(n)). -/
structure Model (S : Type*) where
  initial : S
  step : S → ℝ → ℝ → S → Prop
  nonneg : ∀ {s a b t}, step s a b t → 0 ≤ a ∧ 0 ≤ b

/-- Finite executions from the initial state with accumulated actual and comparison costs. -/
inductive Run {S : Type*} (M : Model S) : S → ℝ → ℝ → Prop
  | start : Run M M.initial 0 0
  | next {s t A B a b} : Run M s A B → M.step s a b t → Run M t (A+a) (B+b)

/-- All states are feasible states. A uniform aggregate upper bound on every operation
sequence implies a positive state potential giving the per-operation upper bound. -/
theorem main : ∀ {S : Type*} (M : Model S), (∀ s, ∃ A B, Run M s A B) →
  ∀ C D : ℝ, 0 < C → (∀ s A B, Run M s A B → A ≤ C*B+D) →
  ∃ Φ : S → ℝ, (∀ s, 0 < Φ s) ∧ ∀ s a b t, M.step s a b t → a + Φ t - Φ s ≤ C*b := by sorry
end OMA.S_mo_71128
