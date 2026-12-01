import Mathlib
/-! # The Shilov boundary of the polydisc
https://mathoverflow.net/questions/461106

We use the function-theoretic formulation for functions holomorphic on a neighborhood of the closed polydisc. -/
namespace OMA.S_mo_461106
abbrev X (n : ℕ) := Fin n → ℂ
def D (n : ℕ) : Set (X n) := {z | ∀ i, ‖z i‖ ≤ 1}
def T (n : ℕ) : Set (X n) := {z | ∀ i, ‖z i‖ = 1}
def Boundary (n : ℕ) (E : Set (X n)) := E ⊆ D n ∧ IsClosed E ∧ ∀ f : X n → ℂ, (∃ U : Set (X n), IsOpen U ∧ D n ⊆ U ∧ DifferentiableOn ℂ f U) → ∀ x ∈ D n, ∃ y ∈ E, ‖f x‖ ≤ ‖f y‖
theorem main : ∀ n : ℕ, 0 < n → IsLeast {E | Boundary n E} (T n) := by sorry
end OMA.S_mo_461106
