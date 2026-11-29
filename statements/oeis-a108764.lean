import Mathlib

/-!
# OEIS A108764

Source: https://oeis.org/A108764
Credit: @JensFred

The source states that the supersingular primes are exactly the listed
15 primes. A108764 consists of products p*q from this set, allowing p=q.
-/

namespace OMA.S_oeis_a108764

def supersingularPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

def IsA108764 (s : Set ℕ) : Prop :=
  ∀ n : ℕ, n ∈ s ↔ ∃ p ∈ supersingularPrimes, ∃ q ∈ supersingularPrimes, p * q = n

theorem main : ∃! s : Set ℕ, IsA108764 s := by
  sorry

end OMA.S_oeis_a108764
