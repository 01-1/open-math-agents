import Mathlib

/-! # Proving infinitely many primes using algebraic geometry ideas

Source: https://mathoverflow.net/questions/315990
-/
namespace OMA.S_mo_315990

theorem main : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite ∧
    {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by sorry

end OMA.S_mo_315990
