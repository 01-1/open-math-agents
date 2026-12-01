import Mathlib

/-!
# When does `n` divide `C(n-2, k)`: the case `n = 2k+2`

The question observes that for `n = 2k+2` one has `C(n-2, k) / n = C_k / 2` with `C_k`
the `k`-th Catalan number, so `n ∣ C(n-2, k)` holds iff `C_k` is even, which by Kummer's
theorem happens unless `k + 1` is a power of 2. Formalized here (only a finite range, not
the full claim, and not the general question for arbitrary pairs `k, n`): for every
`k ≤ 100`, `2k+2` divides `C(2k+2-2, k)` if and only if `k + 1` is not a power of 2.

Source: https://mathoverflow.net/questions/394498

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_394498

theorem main : ∀ k : ℕ, k ≤ 100 →
    ((2 * k + 2) ∣ Nat.choose (2 * k + 2 - 2) k ↔ ¬ ∃ j : ℕ, k + 1 = 2 ^ j) := by
  sorry

end OMA.S_mo_394498
