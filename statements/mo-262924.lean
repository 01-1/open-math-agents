import Mathlib

/-!
# Fixed-precision non-identifiability of the exponential coefficients

Source: https://mathoverflow.net/questions/262924/numerical-algorithm-for-extracting-the-coefficients-of-transseries
Credit: @parton69

Assume a fixed absolute error tolerance `ε` for values on the entire
positive half-line. For every integer index `k` and every prescribed
coefficient `D>0`, a one-sector signal can remain everywhere between
zero and `ε` while its sector expansion starts at `x^k` with coefficient
`D`. The scale `a>0` and the zero ordinary power-series part can both
be known. Removing the exponential scale and the power leaves
`D * exp(-L*x)`, which has a convergent expansion at zero.

The identically zero output therefore meets the same value-error bound
for arbitrarily different coefficients at every specified index.
-/

namespace OMA.S_mo_262924

open Filter
open scoped Topology

noncomputable def signal (a D L : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  D * x^k * Real.exp (-a/x - L*x)

theorem main : ∀ (a ε D : ℝ), 0 < a → 0 < ε → 0 < D → ∀ k : ℤ,
    ∃ L : ℝ, 0 < L ∧
      (∀ x : ℝ, 0 < x → 0 ≤ signal a D L k x ∧ signal a D L k x ≤ ε ∧
        Real.exp (a/x) * signal a D L k x / x^k = D * Real.exp (-L*x)) ∧
      Tendsto (fun x => Real.exp (a/x) * signal a D L k x / x^k) (𝓝[>] 0) (𝓝 D) := by
  sorry

end OMA.S_mo_262924
