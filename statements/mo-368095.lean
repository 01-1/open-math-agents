import Mathlib

/-!
# The multinomial identity at the start of a question on a multinomial summation

For a probability vector `p = (p_1, ..., p_K)` (nonnegative reals summing to `1`)
and `m : ℕ`, the multinomial theorem gives
`∑_{m_1+...+m_K=m} m!/(m_1!...m_K!) ∏ p_i^{m_i} = 1`.
This is the identity the question states as known (the case `B = 1` of the sum
it then asks about); only this stated special case is formalized. The sum runs
over all `k : Fin K → ℕ` with `∑ k i = m`, written with `Finset.piAntidiag`.

Source: https://mathoverflow.net/questions/368095

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_368095

theorem main : ∀ (K m : ℕ) (p : Fin K → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
      (Nat.multinomial (Finset.univ : Finset (Fin K)) k : ℝ) * ∏ i, p i ^ k i = 1 := by sorry

end OMA.S_mo_368095
