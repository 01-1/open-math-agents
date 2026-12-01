import Mathlib

/-! # Linear exponential sum with gcd
Source: https://mathoverflow.net/questions/326099
-/
namespace OMA.S_mo_326099

noncomputable def root (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

/-- The rectangular exponential sum, with the four finite sums reordered. -/
noncomputable def total (q D : ℕ) : ℂ :=
  ∑ h ∈ Finset.range q, ∑ k ∈ Finset.range q,
  ∑ d ∈ Finset.range D, ∑ e ∈ Finset.range D,
  (Nat.gcd ((h+1)+(k+1)) q : ℂ) * root q ^ ((d+1)*(h+1)+(e+1)*(k+1))

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q D : ℕ, 0 < q → 0 < D →
  ‖total q D‖ ≤ C * ((q : ℝ) ^ (2 + ε) + (D : ℝ)^2) := by sorry
end OMA.S_mo_326099
