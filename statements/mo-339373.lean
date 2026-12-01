import Mathlib
/-! # On a paper of Alain Connes entitled 'Around Wilson's Theorem '
https://mathoverflow.net/questions/339373

A rational-approximation upper bound for the sum. At rational multiples of π the error term vanishes, leaving at most the prime count plus a constant depending only on the denominator.
-/
namespace OMA.S_mo_339373
noncomputable def S (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 n, Real.sin (((i-1).factorial : ℝ) * x / i)^2

theorem main : ∀ (n q : ℕ) (p : ℤ) (x : ℝ), 0 < q →
 S n x ≤ ((Finset.Icc 1 n).filter Nat.Prime).card + (2*q+8 : ℕ) +
 (x - p * Real.pi / q)^2 * ∑ i ∈ Finset.Icc 1 n, (((i-1).factorial : ℝ) / i)^2 := by sorry
end OMA.S_mo_339373
