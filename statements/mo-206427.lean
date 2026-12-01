import Mathlib

/-!
# The lonely runner conjecture

Source: https://en.wikipedia.org/wiki/Lonely_runner_conjecture · conjectured by J. M. Wills (1967)
and T. W. Cusick (1973); known for at most seven runners.

Conjecture: given `n` runners on a circular track of circumference `1` with pairwise distinct
constant speeds, each runner is at some time at distance at least `1/n` from every other runner.

Credit: @jazspid
-/

namespace OMA.S_mo_206427

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

/-- The lonely runner conjecture: some time makes a chosen runner lonely. -/
theorem main :
    ∀ (n : ℕ) (v : Fin n → ℕ), 2 ≤ n →
      (∀ i, 0 < v i) →
        (∀ i j, v i = v j → i = j) →
          ∀ i : Fin n, ∃ t : ℝ, ∀ j : Fin n, j ≠ i →
            1 / (n : ℝ) ≤ distToInt (t * ((v i : ℝ) - (v j : ℝ))) := by
  sorry

end OMA.S_mo_206427
