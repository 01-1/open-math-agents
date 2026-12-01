import Mathlib

/-! # On the integer of the form p^a q^b closest to a given integer N
https://mathoverflow.net/questions/457470
-/
namespace OMA.S_mo_457470

/-- Scan the possible exponents of `q`, using an integer logarithm to fill in the exponent of `p`. -/
def closest (p q N : ℕ) : ℕ :=
  (Finset.range (Nat.log q N + 1)).sup fun b => p ^ Nat.log p (N / q ^ b) * q ^ b

theorem main : ∀ p q N : ℕ, p.Prime → q.Prime → p ≠ q → 0 < N →
    (∃ a b : ℕ, closest p q N = p ^ a * q ^ b) ∧ closest p q N ≤ N ∧
    ∀ a b : ℕ, p ^ a * q ^ b ≤ N → p ^ a * q ^ b ≤ closest p q N := by sorry

end OMA.S_mo_457470
