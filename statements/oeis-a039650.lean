import Mathlib

/-!
# OEIS A039650

Source: https://oeis.org/A039650
Credit: @JensFred

Starting at each positive integer n, repeatedly apply x ↦ φ(x) + 1.
The sequence entry is the prime reached by this iteration.
-/

namespace OMA.S_oeis_a039650

def phiPlusOne (n : ℕ) : ℕ := Nat.totient n + 1

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Nat.Prime (phiPlusOne^[k] n) := by
  sorry

end OMA.S_oeis_a039650
