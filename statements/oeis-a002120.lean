import Mathlib

/-!
# OEIS A002120

Source: https://oeis.org/A002120
Credit: @JensFred

The source sequence has offset 1, with a(1) = 0 and a(2) = -2. To make
the sequence a unique function on all of ℕ, this statement explicitly extends
it by a(0) = 0. For n > 2, a(n) + a(n-2) subtracts a(n-q) for every odd prime
q < n. This is the listed terms a(n-3), a(n-5), ..., through the largest
prime below n. The result is (-1)^(n+1) * n when n is prime and 0 otherwise.
-/

namespace OMA.S_oeis_a002120

def IsA002120 (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ a 2 = -2 ∧
    ∀ n : ℕ, 2 < n →
      a n + a (n - 2) -
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
        if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0

theorem main : ∃! a : ℕ → ℤ, IsA002120 a := by
  sorry

end OMA.S_oeis_a002120
