import Mathlib

/-!
# OEIS A141387

Source: https://oeis.org/A141387
Credit: @JensFred

The triangle is indexed by n ≥ 0 and 0 ≤ m ≤ n, with T(n,m) = n + 2m(n-m).
-/

namespace OMA.S_oeis_a141387

def IsA141387 (T : {x : ℕ × ℕ // x.2 ≤ x.1} → ℕ) : Prop :=
  ∀ x : {x : ℕ × ℕ // x.2 ≤ x.1},
    T x = x.1.1 + 2 * x.1.2 * (x.1.1 - x.1.2)

theorem main : ∃! T : {x : ℕ × ℕ // x.2 ≤ x.1} → ℕ, IsA141387 T := by
  sorry

end OMA.S_oeis_a141387
