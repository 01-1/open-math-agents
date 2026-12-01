import Mathlib

/-!
# Alternating sums of k-th powers equal to the parity of n(n+1)/2
The question asks, for fixed k, whether for all large n there are signs with
+-1^k +- 2^k +- ... +- n^k = (n(n+1)/2) mod 2.

This file formalizes only a finite special case: for each k in {1, 2, 3} and each
n with 12 <= n <= 40, such signs exist. The question for all large n and all k is
not formalized.

Source: https://mathoverflow.net/questions/296667

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_296667

theorem main : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ n ∈ Finset.Icc 12 40,
    ∃ ε : ℕ → ℤ, (∀ i < n, ε i = 1 ∨ ε i = -1) ∧
      ∑ i ∈ Finset.range n, ε i * ((i : ℤ) + 1) ^ k = ((n * (n + 1) / 2 % 2 : ℕ) : ℤ) := by sorry

end OMA.S_mo_296667
