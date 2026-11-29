import Mathlib

/-!
# OEIS A058048

Source: https://oeis.org/A058048
Credit: @JensFred

For a prime P, start at N > 1 and repeatedly apply the following rule. Let F
be the smallest nontrivial factor of the current value. If F > P, replace the
value by value * P + 1; otherwise divide by F. A prime P belongs to the
sequence exactly when some starting value has every iterate greater than 1.
-/

namespace OMA.S_oeis_a058048

def generalizedCollatzStep (p x : ℕ) : ℕ :=
  if p < Nat.minFac x then x * p + 1 else x / Nat.minFac x

def A058048 : Set ℕ :=
  {p | Nat.Prime p ∧ ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, 1 < (generalizedCollatzStep p)^[k] n}

theorem main :
    ∀ p : ℕ,
      p ∈ A058048 ↔
        Nat.Prime p ∧ ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, 1 < (generalizedCollatzStep p)^[k] n := by
  sorry

end OMA.S_oeis_a058048
