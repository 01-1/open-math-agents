import Mathlib

/-!
# OEIS A016054

Source: https://oeis.org/A016054
Credit: @JensFred

A016054 is the set of positive integers n for which the base-13 repunit
(13^n - 1) / 12 is prime. The source sequence has offset 1.
-/

namespace OMA.S_oeis_a016054

def A016054 : Set ℕ := {n | Nat.Prime ((13 ^ n - 1) / 12)}

theorem main :
    ∀ n : ℕ, n ∈ A016054 ↔ Nat.Prime ((13 ^ n - 1) / 12) := by
  sorry

end OMA.S_oeis_a016054
