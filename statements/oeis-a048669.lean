import Mathlib

/-!
# OEIS A048669

Source: https://oeis.org/A048669
Credit: @JensFred

The OEIS comment defines g(n) as the least interval length such that every
interval of that many consecutive integers contains an integer coprime to n.
The quantifier over starting integers ranges over all integers, not just
1 through n - 1. The offset is 1.
-/

namespace OMA.S_oeis_a048669

def IsA048669 (g : {n : ℕ // 1 ≤ n} → ℕ) : Prop :=
  ∀ n : {n : ℕ // 1 ≤ n},
    Set.IsLeast
      {m : ℕ | ∀ i : ℤ, ∃ j : ℕ, j < m ∧ Nat.Coprime (Int.natAbs (i + (j : ℤ))) n.1}
      (g n)

theorem main : ∃! g : {n : ℕ // 1 ≤ n} → ℕ, IsA048669 g := by
  sorry

end OMA.S_oeis_a048669
