import Mathlib

/-!
# p-adic valuation of the Legendre polynomial value P_n(p): finite check

The question (https://mathoverflow.net/questions/269212) observes numerically that for odd `p`,
`M_n(p) = ∑_k C(n,k)^2 (p-1)^k` has the same `p`-adic valuation as `P_n(p)`, where `P_n` is the
`n`-th Legendre polynomial, and asks whether this holds for all odd `p`.
Here `P_n(x) = ∑_{k=0}^n C(n,k) C(n+k,k) ((x-1)/2)^k` (the standard explicit formula; for odd `p`
and natural `n` the value `P_n(p)` is a natural number, written with `(p-1)/2` computed exactly).
This statement formalizes only a finite special case of the question: the valuations agree for
`p ∈ {3, 5, 7, 11, 13}` and all `n ≤ 24`. The general claim is not covered.

Source: https://mathoverflow.net/questions/269212

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_269212

/-- `P_n(p)` for odd `p`, via `P_n(x) = ∑ C(n,k) C(n+k,k) ((x-1)/2)^k`. -/
def legendreAt (n p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k * ((p - 1) / 2) ^ k

/-- `M_n(p) = ∑ C(n,k)^2 (p-1)^k`. -/
def M (n p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (p - 1) ^ k

theorem main : ∀ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), ∀ n ≤ 24,
    padicValNat p (legendreAt n p) = padicValNat p (M n p) := by sorry

end OMA.S_mo_269212
