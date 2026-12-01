import Mathlib
/-! # p-adic logarithms with fixed precision
Source: https://mathoverflow.net/questions/391223
-/
namespace OMA.S_mo_391223
/-- Remove the power of p and take the principal-unit series after raising the
unit to p-1. This gives the usual p-adic logarithm on positive integers. -/
noncomputable def logNat (p : ℕ) [Fact p.Prime] (a : ℕ) : ℚ_[p] :=
  let u : ℚ_[p] := (a / p ^ padicValNat p a : ℕ);
  let t : ℚ_[p] := 1 - u ^ (p-1);
  (∑' j : ℕ, t ^ (j+1) / ((j : ℚ_[p])+1)) / (1-(p : ℚ_[p]))

/-- A literal fixed-precision formulation: every positive representative of the
input balls is required to give the asserted p-adic error bound. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (D g n : ℕ), 0 < D → 0 < g → 0 < n →
  let A := g^n % p^D
  ∀ a b : ℕ, 0 < a → 0 < b → a % p^D = A → b % p^D = g % p^D →
    logNat p b ≠ 0 ∧ ‖logNat p a / logNat p b - (n : ℚ_[p])‖ ≤ (1 / (p : ℝ))^(D-1) := by sorry
end OMA.S_mo_391223
