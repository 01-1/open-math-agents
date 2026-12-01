import Mathlib

/-!
# A binomial-Stirling sum equal to n^n

The question (https://mathoverflow.net/questions/321324) asks for a closed form of
`∑_{k=1}^n C(n,k) (k! S(n,k))^2` and, as a related expression, mentions that
`∑_{k=1}^n C(n,k) · k! · S(n,k)` is known to equal `n^n` (S = Stirling numbers of the second kind).
This statement formalizes only that related identity stated in the question (not the squared
sum, whose closed form is the open part): for every `n ≥ 1`,
`∑_{k=1}^n C(n,k) * (k! * S(n,k)) = n^n`, with `S` Mathlib's `Nat.stirlingSecond`.

Source: https://mathoverflow.net/questions/321324

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_321324

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 n, n.choose k * (k.factorial * Nat.stirlingSecond n k) = n ^ n := by sorry

end OMA.S_mo_321324
