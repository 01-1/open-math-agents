import Mathlib

/-!
# How this expression leads to the given sequence (triangle from fractional iteration of `e^x - 1`)

Source: https://mathoverflow.net/questions/133593

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question quotes an OEIS triangle, 1, 1, 3, 1, 13, 18, 1, 50, 205, 180, 1, 201, 1865, 4245, 2700,
1, 875, 16674, ..., and the rule that the polynomial `A(n; x)` for the `n`-th row satisfies
`A(n; x) = ∑_{k=0}^{n-1} Stirling₂(n, k) * A(k; x) * x` with `A(1; x) = 1`. The asker notes that
`A(0; x)` is not specified and assumes `A(0; x) = 0`.

This file formalizes exactly that reading: for every family `A : ℕ → ℤ[X]` with `A 0 = 0`,
`A 1 = 1` and the recursion for all `n ≥ 2`, the polynomials `A 2, ..., A 6` are
`x`, `x + 3x²`, `x + 13x² + 18x³`, `x + 50x² + 205x³ + 180x⁴`,
`x + 201x² + 1865x³ + 4245x⁴ + 2700x⁵`, i.e. their coefficient lists (after the vanishing
constant term) are the successive rows `1`, `1 3`, `1 13 18`, `1 50 205 180`, `1 201 1865 4245 2700`
of the quoted triangle, and the first three coefficients of `A 7` are `1, 875, 16674`
(the question quotes only the beginning of this row). Only these quoted terms are formalized,
not the full OEIS triangle.
-/

namespace OMA.S_mo_133593

open Polynomial

theorem main : ∀ A : ℕ → ℤ[X], A 0 = 0 → A 1 = 1 →
    (∀ n : ℕ, 2 ≤ n →
      A n = ∑ k ∈ Finset.range n, C ((Nat.stirlingSecond n k : ℕ) : ℤ) * A k * X) →
    A 2 = X ∧
    A 3 = X + C 3 * X ^ 2 ∧
    A 4 = X + C 13 * X ^ 2 + C 18 * X ^ 3 ∧
    A 5 = X + C 50 * X ^ 2 + C 205 * X ^ 3 + C 180 * X ^ 4 ∧
    A 6 = X + C 201 * X ^ 2 + C 1865 * X ^ 3 + C 4245 * X ^ 4 + C 2700 * X ^ 5 ∧
    (A 7).coeff 1 = 1 ∧ (A 7).coeff 2 = 875 ∧ (A 7).coeff 3 = 16674 := by sorry

end OMA.S_mo_133593
