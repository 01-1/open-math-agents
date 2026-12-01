import Mathlib

/-!
# Schur's lower bound for the maximum of character sums, checked for small primes

The question quotes (Davenport, Multiplicative Number Theory, p. 137) Schur's result that for
a prime `p`,
`max_t |Σ_{n ≤ t} (n/p)| > √p / (2π)`,
where `(n/p)` is the Legendre symbol.

Formalized here: this quoted inequality for every prime `p` with `3 ≤ p ≤ 200` (the maximum
over `t` is expressed as the existence of some `t` for which the strict inequality holds).
The general statement for all primes and the actual question (where the maximizing `t` lies,
e.g. `t ≫ p^(1/2+ε)`) are NOT formalized.

Source: https://mathoverflow.net/questions/83378
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_83378

theorem main : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → p ≤ 200 →
    ∃ t : ℕ, Real.sqrt p / (2 * Real.pi) <
      |∑ n ∈ Finset.Icc 1 t, (legendreSym p (n : ℤ) : ℝ)| := by sorry

end OMA.S_mo_83378
